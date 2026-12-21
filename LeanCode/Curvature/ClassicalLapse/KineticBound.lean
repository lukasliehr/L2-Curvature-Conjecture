import Curvature.ClassicalLapse.KineticBound.Point
import Curvature.ClassicalLapse.KineticBound.Momentum
import Curvature.ClassicalLapse.KineticBound.Pairing

/-!
# Kinetic size from the momentum constraint

Part 20, `st:fd207-2:kinetic-bound`. All tests at positive time
are compactly supported, and the lapse only enters through its
range and subharmonicity besides the two evolution equations.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic.Flow
open Harmonic (X volumeMeasure)
open Hilbert (ControlledEnds)
open Hilbert.EndProfile (standard standard_profile)
open Green (Comparison)
open Tensor (ofFormField)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {b t d a R Λ L : ℝ} (F : Flow M b) (ht : t ∈ Ico 0 b)

theorem slice (A : ControlledEnds (F.metric t ht) 1 R Λ) (hL : 2*R ≤ L)
    (ha : 0 ≤ a)
    (h₂ : (F.metric t ht).tensorL2 ((F.metric t ht).ricciJetTensor 0) ≤ ENNReal.ofReal a) :
    let μ := volumeMeasure (F.metric t ht)
    let η := A.cutoff standard L
    |∫ x, η x ^ 4 * F.rate t x ∂μ| ≤
      2 * (eLpNorm (fun x => η x ^ 2 * F.length t x) 2 μ).toReal * (a + error Λ L) := by
  intro μ η
  let hg := F.metric t ht
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  have hc := A.cutoff_smooth standard_profile hL
  have hk := A.cutoff_compact standard_profile hL
  obtain ⟨V,hV,hH,_,hi⟩ := momentum_parts hg (F.regular t ht) (F.symmetric t ht)
    (F.momentum t ht) (F.smooth t ht) hc hk
  let r := fun x => hg.tensorNorm (hg.ricciJetTensor 0 x)
  have hr : Continuous r := continuousOn_univ.mp
    (hg.tensorNorm_regularOn (Sequence.InitialHierarchy.ricci_regular hg 0))
  refine localized A hL ha (F.length_continuous ht) hr.aestronglyMeasurable h₂
    (F.smooth t ht) (F.range t ht) (F.subharmonic t ht) (F.ricci_bound ht)
    (V := V) (fun x => ?_) ?_
  · rw [F.length_eq ht]
    exact hV x
  have hk₄ : HasCompactSupport (fun x => η x ^ 4) := hk.comp_left (g := fun r : ℝ => r ^ 4) (by norm_num)
  have hR : Integrable (fun x => η x ^ 4 * F.ricciTerm ht x) μ :=
    ((hc.continuous.pow 4).mul (F.ricci_continuous ht)).integrable_of_hasCompactSupport
      (hk₄.mul_right (f' := F.ricciTerm ht))
  have he : (fun x => η x ^ 4 * F.rate t x) = fun x =>
      2 * (η x ^ 4 * F.ricciTerm ht x - η x ^ 4 * F.hessianTerm ht x) := by
    funext x
    rw [F.rate_eq ht]
    ring
  change Integrable (fun x => η x ^ 4 * F.hessianTerm ht x) μ at hH
  change (∫ x, η x ^ 4 * F.hessianTerm ht x ∂μ) = -(4 * ∫ x, η x ^ 3 * V x ∂μ) at hi
  rw [he,integral_const_mul,integral_sub hR hH,hi,sub_neg_eq_add]

variable [ConnectedSpace M] {Φ : OpenPartialHomeomorph M X}

/-- No global integrability of the second form at positive time is
assumed. The fields remain indexed by the original real clock. -/
theorem kinetic_bound (hΦ : Φ ∈ maximalAtlas I ∞ M) (hk : IsCompact Φ.sourceᶜ)
    (hT : Φ.target = (Weighted.exterior R : Set X)) (hr : 1 ≤ R)
    (hΛ : ∀ t ∈ Ico 0 b, Comparison (F.g t) Φ Φ.source Λ)
    (hi : (F.metric 0 F.zero).tensorL2 (ofFormField (F.k 0)) < ⊤)
    (ha : 0 ≤ a) (h₂ : ∀ t, ∀ ht : t ∈ Ico 0 b,
      (F.metric t ht).tensorL2 ((F.metric t ht).ricciJetTensor 0) ≤ ENNReal.ofReal a)
    (hd : d ∈ Ico 0 b) :
    (F.metric d hd).tensorL2 (ofFormField (F.k d)) ≤ ENNReal.ofReal
      (((F.metric 0 F.zero).tensorL2 (ofFormField (F.k 0))).toReal + d*a) := by
  let A (t) (h : t ∈ Ico 0 b) := ends (F.metric 0 F.zero) F.complete
    (F.metric t h) hΦ hk hT hr (hΛ 0 F.zero) (hΛ t h)
  let μ := volumeMeasure (F.metric 0 F.zero)
  have hnorm (s) (h : s ∈ Ico 0 b) :
      (F.metric s h).tensorL2 (ofFormField (F.k s)) = eLpNorm (F.length s) 2 μ := by
    rw [IsRiemannian.tensorL2,F.volume s h,show F.length s = _ from funext (F.length_eq h)]
  rw [hnorm 0 F.zero] at hi
  rw [hnorm d hd,hnorm 0 F.zero]
  have hs : Icc 0 d ⊆ Ico 0 b := fun _ h => ⟨h.1,h.2.trans_lt hd.2⟩
  refine weighted_growth (A 0 F.zero) (f := F.length) (v := F.rate) hd.1 ha
    (fun s h => F.length_continuous (hs h)) (F.joint_length.mono (prod_mono hs Subset.rfl))
    (F.joint_rate.mono (prod_mono hs Subset.rfl))
    (fun s h x => (F.has_rate (hs h) x).mono hs) hi ?_
  intro L hL s h
  have hh := F.slice (hs h) (A s (hs h)) hL ha (h₂ s (hs h))
  dsimp only at hh
  rw [F.volume s (hs h)] at hh
  exact hh

end Curvature.ClassicalLapse.Kinetic.Flow
