import Curvature.Strategy.Provisional.Broad
import Curvature.Strategy.RowAgreement.Phase

/-!
# Rays on a common prefix

The ray velocity `nV` of a transported datum has smooth local extensions at the caps. With
`Q⁻¹I ≤ g` and `n ≤ 1` its Euclidean length is at most `√Q`, so it has a flow over the whole
interval and trajectories on `[0,r]` are unique. Hence each ray of a datum agrees on a common prefix
`[0,r]` with a ray of the other datum. A positive lower bound of n is not needed.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.RowAgreement

open Angular (Space Sphere)
open Chart (Form Lin)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (smooth_postcomp smooth_pair)
open Optical.NormalizedPhase.Symbol (good good_open raise_smooth)
open Provisional (rayVelocity IsRay)

variable {S S' : ℝ}

/-! ### The velocity -/

section Velocity
variable (T : TransportedDatum S) (σ : Sign) (θ : Sphere)

theorem lapse_smooth : Slab.Smooth (Icc 0 S) T.slab.n := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  exact T.slab.smooth_n (chartAt Space x) (chart_mem_maximalAtlas x) t ht x (mem_chart_source _ x)

theorem slice_smooth : Slab.Smooth (Icc 0 S) T.slab.slice := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  have h := T.slab.smooth_h (chartAt Space x) (chart_mem_maximalAtlas x) t ht x
    (mem_chart_source _ x)
  exact h.congr (.of_forall fun z => coefficients_self (T.slab.h z.1) x z.2)

theorem phase_smooth : Slab.Smooth (Icc 0 S) fun q => T.v σ q θ :=
  smooth_postcomp (a := fun r : ℝ => σ.val * r) (NormalData.fixed_angle (T.smooth σ) θ) isOpen_univ
    (fun _ _ => mem_univ _) (contDiff_const.mul contDiff_id).contDiffOn

/-- The slice metric with the covector `D_x v_σ`. -/
def symbol (p : Event) : Form Space × Lin Space ℝ := (T.slab.slice p,T.momentum σ p θ)

theorem symbol_smooth : Slab.Smooth (Icc 0 S) (symbol T σ θ) :=
  smooth_pair (slice_smooth T) fun z hz => (phase_smooth T σ θ z hz).spatial

theorem symbol_good {p : Event} (hp : p.1 ∈ Icc 0 S) : symbol T σ θ p ∈ good :=
  ⟨PhaseSlab.slice_invertible (D := T.slab) hp,T.raised_pos hp⟩

/-- The velocity `nV` has smooth local extensions at every point of the closed slab. -/
theorem velocity_smooth : Slab.Smooth (Icc 0 S) (rayVelocity T σ θ) := by
  have h₂ : ContDiffOn ℝ ∞ (fun z : Form Space × Lin Space ℝ => z.2 (z.1.inverse z.2)) good :=
    contDiffOn_snd.clm_apply (raise_smooth.mono inter_subset_left)
  have h₃ : ContDiffOn ℝ ∞ (fun z : Form Space × Lin Space ℝ =>
      (z.2 (z.1.inverse z.2)) ^ (-(1/2) : ℝ) • z.1.inverse z.2) good :=
    (h₂.rpow_const_of_ne fun z hz => hz.2.ne').smul (raise_smooth.mono inter_subset_left)
  exact smooth_postcomp (D := Prod.snd ⁻¹' good)
    (a := fun z : ℝ × Form Space × Lin Space ℝ =>
      z.1 • (z.2.2 (z.2.1.inverse z.2.2)) ^ (-(1/2) : ℝ) • z.2.1.inverse z.2.2)
    (smooth_pair (lapse_smooth T) (symbol_smooth T σ θ)) (good_open.preimage continuous_snd)
    (fun z hz => symbol_good T σ θ hz.1) (contDiffOn_fst.smul (h₃.comp contDiffOn_snd fun _ h => h))

end Velocity

/-- The bounds `0 < n ≤ 1` and `Q⁻¹I ≤ g` in the normal coordinates. -/
structure RayBounds (T : TransportedDatum S) (Q : ℝ) : Prop where
  pos : 0 < Q
  lapse : ∀ t ∈ Icc 0 S, ∀ x : Space, T.slab.n (t,x) ≤ 1
  lower : ∀ t ∈ Icc 0 S, ∀ x v : Space, Q⁻¹ * ‖v‖^2 ≤ T.slab.slice (t,x) v v

namespace RayBounds

variable {T : TransportedDatum S} {Q : ℝ} (h : RayBounds T Q) (σ : Sign) (θ : Sphere)
include h

/-- The Euclidean length of `nV` is at most `√Q`. -/
theorem velocity_le {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) : ‖rayVelocity T σ θ (t,x)‖ ≤ √Q := by
  have h₁ : ‖T.V σ (t,x) θ‖^2 ≤ Q := by
    have h₀ := h.lower t ht x (T.V σ (t,x) θ)
    rwa [T.V_unit (p := (t,x)) ht,inv_mul_le_iff₀ h.pos,mul_one] at h₀
  rw [rayVelocity,norm_smul,Real.norm_of_nonneg (T.slab.positive t ht x).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.lapse t ht x)).trans (Real.le_sqrt_of_sq_le h₁)

theorem exists_flow : ∃ F G : Event → Space, PrefixFlow (Icc 0 S) (rayVelocity T σ θ) F G :=
  prefix_flow T.pos (.inl rfl) (velocity_smooth T σ θ) (Real.sqrt_nonneg Q)
    fun _ ht x => h.velocity_le σ θ ht x

/-- Two trajectories on `[0,r]` with the same initial point are equal. -/
theorem trajectory_unique {r : ℝ} (h₀ : 0 < r) (hr : r ≤ S) {γ w : ℝ → Space} (hi : γ 0 = w 0)
    (hγ : ∀ t ∈ Icc 0 r, HasDerivWithinAt γ (rayVelocity T σ θ (t,γ t)) (Icc 0 r) t)
    (hw : ∀ t ∈ Icc 0 r, HasDerivWithinAt w (rayVelocity T σ θ (t,w t)) (Icc 0 r) t) :
    EqOn γ w (Icc 0 r) := by
  have hs : Icc 0 r ⊆ Icc 0 S := Icc_subset_Icc_right hr
  obtain ⟨F,G,hF⟩ := prefix_flow h₀ (.inl rfl)
    (Prefix.restrict_smooth (velocity_smooth T σ θ) hs) (Real.sqrt_nonneg Q)
    fun _ ht x => h.velocity_le σ θ (hs ht) x
  exact fun t ht => (hF.unique (w 0) γ hi hγ ht).trans (hF.unique (w 0) w rfl hw ht).symm

end RayBounds

end Curvature.Strategy.RowAgreement
