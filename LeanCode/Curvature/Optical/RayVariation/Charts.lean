import Curvature.Optical.NormalizedPhase.SliceTransport
import Curvature.Optical.RayVariation.Construction
import Curvature.Optical.RayVariation.Prefix

/-!
# Chart comparison from a lower differential bound

Lemma `st:fd031-1:phase-charts`. The chart identity expresses each chart through the seed chart
and the ray projection. The seed bounds and the two bounds of the ray differential give the
comparison constant. The inverse of the chart of the slab is the ray projection at the seed
chart inverse, which has the smooth extensions of the ray family at the caps.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Optical

/-- The comparison constant `C(l) = max{1, A₀²/(ml²), MS²A₀²}`. -/
def NormalBounds.chartConstant (B : NormalBounds) (l : ℝ) :=
  max 1 (max (B.A₀^2 / (B.m * l^2)) (B.M * B.S^2 * B.A₀^2))

theorem NormalBounds.one_le_chartConstant (B : NormalBounds) (l : ℝ) : 1 ≤ B.chartConstant l :=
  le_max_left _ _

namespace NormalData

open Angular (Sphere Space)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} {I : Set ℝ} {u : Family}

/-- The chart of the slab at a fixed angle and its inverse `(t,e) ↦ F_t(Φ_σ⁻¹(e),ω)` are smooth
up to the caps. -/
theorem Phase.slab_chart (hu : D.Phase σ I u) (R : D.Rays σ) (w : Sphere)
    {e : Space ≃ₘ[ℝ] PhaseSpace w} (he : ⇑e = Φ D.a σ w) :
    SliceDiffeo I (fun p : Event => Ψ u p.1 w p.2) (fun p => R.F (p.1,e.symm p.2,w)) := by
  refine ⟨Ψ_smooth hu.smooth w,?_,fun t ht x => (hu.ray_inverse R ht w he).2 x,fun t ht z => ?_⟩
  · rintro ⟨t,z⟩ ⟨ht,_⟩
    have hs : Slab.Germ I (fun p : ℝ × PhaseSpace w => e.symm p.2) (t,z) :=
      ⟨univ,_,isOpen_univ,mem_univ _,(e.symm.contDiff.comp contDiff_snd).contDiffOn,.rfl⟩
    exact Slab.Germ.substitute (f := fun p : Event => R.F (p.1,p.2,w))
      (a := fun p : ℝ × PhaseSpace w => e.symm p.2)
      (fixed_angle R.smoothF w (t,e.symm z) ⟨hu.window.subset ht,mem_univ _⟩) hs ⟨ht,mem_univ _⟩
      hu.window.subset
  · change Ψ u t w (R.F (t,e.symm z,w)) = z
    rw [hu.transport R ht _ w,← he,e.apply_symm_apply]

/-- The comparison constant given by a lower bound of the ray differential. -/
theorem Phase.comparison_of_lower {τ l : ℝ} (hu : D.Phase σ (Icc 0 τ) u) (R : D.Rays σ)
    (hl : 0 < l) (h : R.Lower τ l) : D.Comparison (Icc 0 τ) u (B.chartConstant l) := by
  refine ⟨B.one_le_chartConstant l,fun t ht w x v => ?_⟩
  have ht' := hu.window.subset ht
  obtain ⟨e,he,-⟩ := D.seed_chart σ w
  let y := e.symm (Ψ u t w x)
  have hx : R.F (t,y,w) = x := (hu.ray_inverse R ht w he).2 x
  have hj : Function.Injective (R.J t y w).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hn := h t ht y w v
    rw [show R.J t y w v = 0 from hv,norm_zero] at hn
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hn hl)
  obtain ⟨q,rfl⟩ : ∃ q, R.J t y w q = v := LinearMap.injective_iff_surjective.mp hj v
  have hd := hu.chart_differential R ht y w q
  rw [hx] at hd
  rw [hd]
  obtain ⟨h₁,h₂⟩ := D.seed_differential σ w y q
  have hm := B.lower_pos
  have hA := B.A₀_pos
  have hS := B.S_pos
  have hM := B.M_pos
  let z := ‖fderiv ℝ (Φ D.a σ w) y q‖
  have hz : 0 ≤ z := norm_nonneg (fderiv ℝ (Φ D.a σ w) y q)
  obtain ⟨g₁,g₂⟩ := D.metric t ht' x (R.J t y w q)
  have hup : ‖R.J t y w q‖ ≤ B.S * B.A₀ * z := by
    refine ((R.J t y w).le_of_opNorm_le (R.J_bound ht' y w) q).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ hS.le
  have hlow : l * z ≤ B.A₀ * ‖R.J t y w q‖ := by
    refine (mul_le_mul_of_nonneg_left h₂ hl.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h t ht y w q) hA.le
  have hC : 0 < B.chartConstant l := zero_lt_one.trans_le (B.one_le_chartConstant l)
  constructor
  · rw [inv_mul_le_iff₀ hC]
    have hc : B.A₀^2 / (B.m * l^2) ≤ B.chartConstant l :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hs := pow_le_pow_left₀ (mul_nonneg hl.le hz) hlow 2
    have hb : z^2 ≤ B.A₀^2 / (B.m * l^2) * (B.m * ‖R.J t y w q‖^2) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      calc z^2 * (B.m * l^2) = B.m * (l * z)^2 := by ring
        _ ≤ B.m * (B.A₀ * ‖R.J t y w q‖)^2 := mul_le_mul_of_nonneg_left hs hm.le
        _ = _ := by ring
    exact hb.trans (mul_le_mul hc g₁ (by positivity) hC.le)
  · have hc : B.M * B.S^2 * B.A₀^2 ≤ B.chartConstant l :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hup 2
    calc _ ≤ B.M * ‖R.J t y w q‖^2 := g₂
      _ ≤ B.M * (B.S * B.A₀ * z)^2 := mul_le_mul_of_nonneg_left hs hM.le
      _ = B.M * B.S^2 * B.A₀^2 * z^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- The spatial gradient of a phase on a closed or half-open prefix never vanishes. -/
theorem Phase.gradient_ne (hu : D.Phase σ I u) {t : ℝ} (ht : t ∈ I) (x : Space) (w : Sphere) :
    momentum u t x w ≠ 0 := by
  obtain ⟨R⟩ := D.ray_existence σ
  obtain ⟨e,he,-⟩ := D.seed_chart σ w
  rw [← (hu.ray_inverse R ht w he).2 x,hu.ray_momentum R ht]
  exact R.nonzero t (hu.window.subset ht) _ w

theorem Phase.Dx_ne (hu : D.Phase σ I u) {t : ℝ} (ht : t ∈ I) (x : Space) (w : Sphere) :
    Dx (slice u t) w x ≠ 0 := fun h => hu.gradient_ne ht x w (by
  rw [momentum,h]
  exact map_zero (InnerProductSpace.toDual ℝ Space).symm)

/-- Lemma `st:fd031-1:phase-charts`. The phase is the transported seed of the given rays. -/
theorem phase_charts (R : D.Rays σ) {τ l : ℝ} (hτ : 0 < τ) (hL : τ ≤ B.L) (hl : 0 < l)
    (h : ∀ t ∈ Icc 0 τ, ∀ (y : Space) (w : Sphere) (v : Space), l * ‖v‖ ≤ ‖R.J t y w v‖) :
    ∃ u : Family, D.Phase σ (Icc 0 τ) u ∧
      (∀ t ∈ Icc 0 τ, ∀ w, ∃ e : Space ≃ₘ[ℝ] PhaseSpace w, ⇑e = Ψ u t w) ∧
      D.Comparison (Icc 0 τ) u (B.chartConstant l) ∧
      (∀ w, ∃ Θ : ℝ × PhaseSpace w → Space,
        SliceDiffeo (Icc 0 τ) (fun p : Event => Ψ u p.1 w p.2) Θ) ∧
      (∀ t ∈ Icc 0 τ, ∀ x w, Dx (slice u t) w x ≠ 0) ∧
      ∀ t ∈ Icc 0 τ, ∀ w, ∃ e : Space ≃ₘ[ℝ] Space, ⇑e = fun y => R.F (t,y,w) := by
  have hu := R.phase_isPhase h hL hl hτ
  refine ⟨R.phase,hu,fun t ht w => (hu.diffeomorphisms R ht w).2,hu.comparison_of_lower R hl h,
    fun w => ?_,fun t ht x w => hu.Dx_ne ht x w,fun t ht w => (hu.diffeomorphisms R ht w).1⟩
  obtain ⟨e,he,-⟩ := D.seed_chart σ w
  exact ⟨_,hu.slab_chart R w he⟩

end NormalData
end Curvature.Optical
