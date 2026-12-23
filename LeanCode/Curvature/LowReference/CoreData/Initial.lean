import Curvature.Initial.SelectedUnscaled
import Curvature.LowReference.CoreData.Spectral
import Curvature.ProductSlab.CapData.Basic
import Curvature.ProductSlab.Completed.CapTrace.Selected
import Curvature.ProductSlab.Completed.CapTrace.Slab

/-!
# The initial pair of the half-waves on the core

For step 2 of `st:fd180-2:core`. On smooth pairs with compact support away from zero the selected
map satisfies `Q h = c_F C_g(λ⁻¹h)`, where `C_g` is the sum of the two signed integrals of the
position and of the velocity. The signed eikonal equations identify `Q h` with the Cauchy pair
`(Ph,TPh)(0)` of the half-wave.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.LowReference.CapCore

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open FIO.Spectral (Core includeCore weighted_rep core_ae)
open Initial.CauchyRows (Rows rep scale)
open Initial.Differentiate (T radial)
open Initial.EnergyMap (synthesis)
open Initial.Inversion (Data Seed p)
open Initial.SelectedInverse (Realization)
open Initial.SelectedUnscaled (Q cF normalized)
open Optical.NormalData (minus plus)
open Optical.NormalizedPhase.Interval
open Parabolic.Graph (Field)
open ProductSlab (capFactor capFactor_pos halfWave_incl)
open ProductSlab.Impulse (SmoothPair component component_neg component_pos halfWave sum_sign)
open Restart.Completed (Energy)
open RicciCoordinates (field)
open Strichartz (Annular partialD wave)
open Strichartz.CapTrace (capPhase class_smul position position_trace slice_form speed speed_eq
  velocity velocity_trace wave_parts)
open Strichartz.FixedFace (WaveData initial jointPhase)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- The density `λ⁻¹h_σ` of the half-wave. -/
def amplitude (f : Space → ℂ × ℂ) (σ : Sign) (ξ : Space) : ℂ := (‖ξ‖:ℂ)⁻¹ * component (f ξ) σ

section Synthesis

/-- The stored coefficients of an element of the core are `λ⁻¹h_σ`. -/
theorem core_rep (u : Core) (i : Fin 2) (σ : Sign)
    (h : ∀ ξ, component (corePair u ξ) σ = (u i).val ξ) :
    rep (scale.symm (FIO.value (includeCore u))) i =ᵐ[volume] amplitude (corePair u) σ := by
  have h₁ : ⇑(FIO.value (includeCore u) i) =ᵐ[volume] (u i).val := FIO.Spectral.entry_ae (u i)
  filter_upwards [h₁] with ξ hξ
  have h₂ : rep (scale.symm (FIO.value (includeCore u))) i ξ =
      ‖ξ‖⁻¹ • FIO.value (includeCore u) i ξ := by
    rw [rep,scale.apply_symm_apply]
    rfl
  rw [h₂,hξ,amplitude,h,Complex.real_smul,Complex.ofReal_inv]

variable {g gbar : Field} {V : Seed} {d : Data g gbar V (3/2)} {r : Rows d 4}

theorem amplitude_annular (u : Core) (σ : Sign) : Annular (amplitude (corePair u) σ) :=
  (corePair_smooth u).annular σ

/-- The selected synthesis on the core is the sum of the two signed Cauchy pairs. -/
theorem core_synthesis (H : Realization d r) (u : Core) :
    ((synthesis r (scale.symm (FIO.value (includeCore u)))).fst.value : Space → ℂ) =ᵐ[volume]
        position (p V plus) (amplitude (corePair u) plus) +
          position (p V minus) (amplitude (corePair u) minus) ∧
      ((synthesis r (scale.symm (FIO.value (includeCore u)))).snd : Space → ℂ) =ᵐ[volume]
        velocity g plus.val (p V plus) (amplitude (corePair u) plus) +
          velocity g minus.val (p V minus) (amplitude (corePair u) minus) := by
  have c₀ := core_rep u 0 plus fun ξ => component_pos _
  have c₁ := core_rep u 1 minus fun ξ => component_neg _
  obtain ⟨a₁,b₁,ha₁,hb₁,k₁⟩ := (amplitude_annular u plus).support
  obtain ⟨a₂,b₂,ha₂,hb₂,k₂⟩ := (amplitude_annular u minus).support
  have hb : Initial.CauchyOrigin.Bounded (max b₁ b₂)
      (scale.symm (FIO.value (includeCore u))) := fun i => by
    fin_cases i
    · filter_upwards [c₀,k₁] with ξ hξ h hn
      exact hξ.trans (h fun hm => (not_le.mpr ((le_max_left b₁ b₂).trans_lt hn)) hm.2)
    · filter_upwards [c₁,k₂] with ξ hξ h hn
      exact hξ.trans (h fun hm => (not_le.mpr ((le_max_right b₁ b₂).trans_lt hn)) hm.2)
  have hq := H.original ((ha₁.trans hb₁).trans_le (le_max_left b₁ b₂)) hb
  have rad {a b : Space → ℂ} (h : a =ᵐ[volume] b) : radial a =ᵐ[volume] radial b :=
    h.mono fun ξ e => congrArg ((‖ξ‖:ℂ) * ·) e
  have hc (σ : Sign) : Initial.CauchyOrigin.speed g V σ = fun z => (speed g (p V σ) z : ℂ) :=
    funext fun z => congrArg Complex.ofReal (speed_eq g V σ z)
  refine ⟨hq.position_ae.trans (.of_eq ?_),hq.velocity_ae.trans (.of_eq ?_)⟩
  · rw [Initial.CauchyOrigin.position,Initial.Differentiate.congr _ _ c₀,
      Initial.Differentiate.congr _ _ c₁]
    rfl
  · rw [Initial.CauchyOrigin.velocity,Initial.Differentiate.congr _ _ (rad c₀),
      Initial.Differentiate.congr _ _ (rad c₁),velocity,velocity,← hc,← hc,smul_sub,sub_eq_add_neg,
      ← neg_smul]
    simp [plus,minus]

end Synthesis

section Traces

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε m η : ℝ} (hW : WaveData D Λ K ε m η)
  {g gbar : Field} {V : Seed} {d : Data g gbar V (3/2)} {r : Rows d 4} (H : Realization d r)
  (hg : D.form D.full (initial D.toFramed) = field g)
  (hp : ∀ σ, capPhase (jointPhase D σ) (slice (initial D.toFramed)) = p V σ)

/-- The half-wave on the product as the sum over the two signs. -/
theorem halfWave_two (f : Space → ℂ × ℂ) : (halfWave D.phaseAt f ∘ incl : D.full.J × Space → ℂ) =
    fun q => wave (jointPhase D plus) (amplitude f plus) q +
      wave (jointPhase D minus) (amplitude f minus) q := by
  funext q
  rw [Function.comp_apply,halfWave_incl,sum_sign]
  rfl

include hW in
theorem amplitude_parts (u : Core) (σ : Sign) :
    Strichartz.FixedFace.SmoothParts A (wave (jointPhase D σ) (amplitude (corePair u) σ)) :=
  wave_parts (hW.phase σ).smooth (amplitude_annular u σ)

include hW in
theorem halfWave_partial (u : Core) (α : Fin 4) (q : D.full.J × Space) :
    partialD (D.setting D.full) (halfWave D.phaseAt (corePair u) ∘ incl) α q =
      partialD (D.setting D.full) (wave (jointPhase D plus) (amplitude (corePair u) plus)) α q +
        partialD (D.setting D.full) (wave (jointPhase D minus) (amplitude (corePair u) minus))
          α q := by
  rw [halfWave_two]
  have h := mvfderiv_add ((amplitude_parts hW u plus).mdifferentiable q)
    ((amplitude_parts hW u minus).mdifferentiable q)
  exact DFunLike.congr_fun h ((D.setting D.full).e α q)

include hW H hg hp

/-- On the core the selected map Q gives the initial position and velocity of the half-wave. -/
theorem core_traces (u : Core) :
    ((Q r (FIO.value (includeCore u))).fst.value : Space → ℂ) =ᵐ[volume]
        (fun x => halfWave D.phaseAt (corePair u) (0,x)) ∧
      ((Q r (FIO.value (includeCore u))).snd : Space → ℂ) =ᵐ[volume] fun x =>
        partialD (D.setting D.full) (halfWave D.phaseAt (corePair u) ∘ incl) 0
          (initial D.toFramed,x) := by
  have L := ProductSlab.slice_level (J := D.full.J) (initial D.toFramed)
  have hg' : Strichartz.CapTrace.leafForm (D.metric D.full) (slice (initial D.toFramed)) =
      field g := (slice_form D.toFramed _).trans hg
  obtain ⟨h₁,h₂⟩ := core_synthesis H u
  obtain ⟨e₁,e₂⟩ := class_smul cF _ h₁ h₂
  have hc : (cF : ℝ) = capFactor := rfl
  rw [normalized]
  refine ⟨e₁.trans (.of_eq (funext fun x => ?_)),e₂.trans (.of_eq (funext fun x => ?_))⟩
  · have hq := congrFun (halfWave_two (D := D) (corePair u)) (slice (initial D.toFramed) x)
    have t (σ : Sign) := congrFun (position_trace (jointPhase D σ) (slice (initial D.toFramed))
      (amplitude (corePair u) σ)) x
    refine Eq.trans ?_ hq.symm
    refine Eq.trans ?_ (congrArg₂ (· + ·) (t plus) (t minus)).symm
    rw [hp,hp,hc,smul_add]
    rfl
  · have t (σ : Sign) := congrFun (velocity_trace (D.setting D.full) L hg' (hW.phase σ).smooth
      (fun x => (hW.phase σ).equation (D.slab D.full) (slice (initial D.toFramed) x))
        (amplitude_annular u σ)) x
    refine Eq.trans ?_ (halfWave_partial hW u 0 (slice (initial D.toFramed) x)).symm
    refine Eq.trans ?_ (congrArg₂ (· + ·) (t plus) (t minus)).symm
    rw [hp,hp,hc,smul_add]
    rfl

end Traces

end Curvature.LowReference.CapCore
