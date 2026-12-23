import Curvature.LowReference.CoreData.Bounds
import Curvature.LowReference.CoreData.Initial

/-!
# Core data from a selected cap map

Steps 1 and 2 of `st:fd180-2:core`. The wave data on a product and the realization of the selected
cap map for the initial metric and the initial phases give the space `X_*` with the cap map `A₀`.
On the smooth core `A₀h = (Ph,TPh)(0)`. The inverse of the cap map has norm at most
`max(1,C_sel/(2π)^{3/2})` from the cap norm to `X_*`. Together with a bound of the classical
residual of the half-waves on the core this is the core data of Definition `st:fm161-3:cap-data`.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 480000

namespace Curvature.LowReference.CapCore

open Angular (Space Sphere)
open FIO.Spectral (Core homogeneous includeCore)
open Initial.CauchyRows (Rows)
open Initial.EnergyMap (cost)
open Initial.Inversion (Data Seed p)
open Initial.SelectedInverse (Realization)
open Initial.SelectedUnscaled (Q)
open Optical.NormalizedPhase.Interval
open Parabolic.Graph (Field)
open ProductSlab (CapBounds CapGraph CoreData capFactor capMap capMap_dense capSize chartWeight)
open ProductSlab.Impulse (SmoothPair capOpNorm halfWave spectralWeight)
open Restart.Completed (Graph sizeZ)
open RicciCoordinates (field)
open Strichartz (Coefficients boxD partialD)
open Strichartz.CapTrace (capPhase)
open Strichartz.FixedFace (WaveData initial jointPhase)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε m η : ℝ}

/-- The bound of the classical residual on the smooth core in `Ḣ¹` with the constant α. -/
def ResidualBound (D : ProductSlab.Data S) (α : ℝ) : Prop :=
  ∀ (c : Coefficients) (f : Space → ℂ × ℂ), SmoothPair f → c =ᵐ[volume] f →
    MemLp (boxD (D.setting D.full) (halfWave D.phaseAt f ∘ incl)) 2 (D.vol D.full) ∧
      D.total D.full 2 (ProductSlab.herm (ProductSlab.gradLen (D.setting D.full))
          (boxD (D.setting D.full) (halfWave D.phaseAt f ∘ incl))) ≤
        ENNReal.ofReal α * spectralWeight c

variable (hW : WaveData D Λ K ε m η)
  {g gbar : Field} {V : Seed} {d : Data g gbar V (3/2)} {r : Rows d 4} (H : Realization d r)
  (hm : Initial.Inversion.Metric g) (hg : D.form D.full (initial D.toFramed) = field g)
  (hp : ∀ σ, capPhase (jointPhase D σ) (slice (initial D.toFramed)) = p V σ)
include H hm hg hp

/-- The core data for the half-waves of the wave data. The space is `X_*` with the cap map of
`st:fb179-1:cap-graph`, and the cap constant is at most `max(1,C_sel/(2π)^{3/2})`. -/
theorem exists_core {α : ℝ} (hα : 0 ≤ α) (hres : ResidualBound D α) :
    ∃ (A : CapGraph (D.leaf 0) (chartWeight η)) (_ : CompleteSpace A.Pairs)
      (_ : SeparableSpace A.Pairs) (P : CoreData hW A.Pairs),
      (∀ k, P.spectral k = pairClass (A.pair k)) ∧ (∀ k, P.A₀ k = A.map k) ∧ P.α = α ∧
        P.C_I ≤ max 1 (cost 4 / capFactor) := by
  have h₀ : D.leaf 0 = field g := (D.leaf_eq D.full (initial D.toFramed)).trans hg
  have hb : CapBounds (D.leaf 0) (cost 4) (capMap (interMap (chartWeight η) r)) :=
    h₀ ▸ interMap_bounds r hm H.estimates (chartWeight η)
  have hw : (chartWeight η : ℝ) = η := hW.chart_constants.1
  obtain ⟨A,hA,hc,hs,⟨T,hT⟩,hq,-⟩ := hb.cap_graph
    (hW.chart.sliceMetric (left_mem_Icc.mpr D.pos.le)) (capMap_dense _)
  have hsym (y : Graph (chartWeight η)) : T.symm y = A.map.symm y := by
    refine A.map.injective ?_
    rw [← hT,T.apply_symm_apply,A.map.apply_symm_apply]
  have hnorm (k : A.Pairs) : ENNReal.ofReal ‖k‖ = spectralWeight (pairClass (A.pair k)) +
      ENNReal.ofReal η * sizeZ (D.leaf 0) (Graph.position (T k)) := by
    have h₁ := ProductSlab.slice_sizeZ_top
      (hW.chart.sliceMetric (left_mem_Icc.mpr D.pos.le)) (Graph.position (A.map k))
    rw [A.norm_eq,ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg (chartWeight η).2.1.le
      ENNReal.toReal_nonneg),ENNReal.ofReal_mul (chartWeight η).2.1.le,ENNReal.ofReal_toReal h₁,hT]
    exact congrArg₂ (· + ·) (pairClass_weight _)
      (congrArg (ENNReal.ofReal · * sizeZ (D.leaf 0) (Graph.position (A.map k))) hw)
  have hinit (k : A.Pairs) (f : Space → ℂ × ℂ) (hf : SmoothPair f)
      (hk : pairClass (A.pair k) =ᵐ[volume] f) :
      ((Graph.position (T k)).value : Space → ℂ) =ᵐ[volume]
          (fun x => halfWave D.phaseAt f (0,x)) ∧
        ((Graph.velocity (T k)).value : Space → ℂ) =ᵐ[volume] fun x =>
          partialD (D.setting D.full) (halfWave D.phaseAt f ∘ incl) 0
            (initial D.toFramed,x) := by
    have h₁ : A.pair k = homogeneous (smoothCore hf) := homogeneous_of_class hf hk
    obtain ⟨k',h₂,h₃⟩ := hq (includeCore (smoothCore hf))
    obtain rfl := A.pair_injective (h₁.trans h₂.symm)
    obtain ⟨e₁,e₂⟩ := core_traces hW H hg hp (smoothCore hf)
    obtain ⟨p₁,p₂⟩ := interMap_parts (chartWeight η) r (includeCore (smoothCore hf))
    rw [hT,h₃,p₁]
    exact ⟨e₁,p₂.symm.trans e₂⟩
  have hcore (u : Core) (k : A.Pairs) (hk : A.pair k = homogeneous u) :
      pairClass (A.pair k) =ᵐ[volume] corePair u := by
    rw [hk]
    exact homogeneous_class u
  let P : CoreData hW A.Pairs :=
    { spectral := pairClass ∘ₗ A.pair
      spectral_injective := pairClass_injective.comp A.pair_injective
      A₀ := T
      norm_eq := hnorm
      core_mem := fun f hf => (hA.core (smoothCore hf)).imp fun k hk =>
        hcore (smoothCore hf) k hk
      core_dense := hA.dense.mono (by
        rintro k ⟨u,hu⟩
        exact ⟨corePair u,corePair_smooth u,hcore u k hu⟩)
      core_initial := hinit
      α := α
      α_nonneg := hα
      residual := fun k f hf hk => hres _ f hf hk }
  refine ⟨A,hc,hs,P,fun _ => rfl,hT,rfl,?_⟩
  refine csInf_le ⟨0,fun c hc => hc.1⟩ ⟨zero_le_one.trans (le_max_left _ _),fun y => ?_⟩
  change ‖T.symm y‖ ≤ _ * capSize (D.leaf 0) y
  rw [hsym]
  exact hA.inverse y

end Curvature.LowReference.CapCore
