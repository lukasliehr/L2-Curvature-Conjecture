import Curvature.Optical.RayVariation.Slices

/-!
# Lower ray differential from prefix chart comparison

Lemma `st:fd031-1:prefix-variation`. Differentiation of the chart identity bounds the ray
differential from below at the times of the given phase. The uniform time modulus carries half
of this bound over a fixed increment, also past a time where the phase is not defined.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Optical

namespace NormalBounds

variable (B : NormalBounds)

/-- The lower bound `d = (A₀√(M C_Φ))⁻¹` for the ray differential on the prefix. -/
def lowerRate (C : ℝ) := (B.A₀ * √(B.M * C))⁻¹

/-- The increment `c_* = d/(2D)`. -/
def increment (C : ℝ) := B.lowerRate C / (2 * B.D)

theorem A₀_pos : 0 < B.A₀ := zero_lt_one.trans_le B.one_le

variable {C : ℝ} (hC : 1 ≤ C)
include hC

theorem lowerRate_pos : 0 < B.lowerRate C :=
  inv_pos.mpr (mul_pos B.A₀_pos
    (Real.sqrt_pos.mpr (mul_pos B.M_pos (zero_lt_one.trans_le hC))))

theorem increment_pos : 0 < B.increment C :=
  div_pos (B.lowerRate_pos hC) (mul_pos two_pos B.D_pos)

end NormalBounds

namespace NormalData

open Angular (Sphere Space)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} {I : Set ℝ} {u : Family} {t : ℝ}

theorem diffeomorph_differential {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₘ[ℝ] F) {K : ℝ}
    (h₁ : DifferentialBound e K) (h₂ : DifferentialBound e.symm K) (y v : E) :
    ‖v‖ ≤ K * ‖fderiv ℝ e y v‖ ∧ ‖fderiv ℝ e y v‖ ≤ K * ‖v‖ := by
  refine ⟨?_,(fderiv ℝ e y).le_of_opNorm_le (h₁ y) v⟩
  have h := (fderiv ℝ e.symm (e y)).le_of_opNorm_le (h₂ (e y)) (fderiv ℝ e y v)
  rwa [inverse_differential] at h

/-- Both bounds for the differential of the signed seed chart. -/
theorem seed_differential (D : NormalData B) (σ : Sign) (w : Sphere) (y v : Space) :
    ‖v‖ ≤ B.A₀ * ‖fderiv ℝ (Φ D.a σ w) y v‖ ∧ ‖fderiv ℝ (Φ D.a σ w) y v‖ ≤ B.A₀ * ‖v‖ := by
  obtain ⟨e,he,h₁,h₂⟩ := D.seed_chart σ w
  rw [← he]
  exact diffeomorph_differential (F := PhaseSpace w) e h₁ h₂ y v

theorem differential_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {k : E → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ x, g (f x) = k x) (y v : E) :
    fderiv ℝ g (f y) (fderiv ℝ f y v) = fderiv ℝ k y v := by
  have hc := ((hg.differentiable (by simp) (f y)).hasFDerivAt.comp y
    (hf.differentiable (by simp) y).hasFDerivAt).fderiv
  rw [show g ∘ f = k from funext h] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The differential of the chart identity `Ψ_t ∘ F_t = Φ_σ`. -/
theorem Phase.chart_differential (hu : D.Phase σ I u) (R : D.Rays σ) (ht : t ∈ I) (y : Space)
    (w : Sphere) (v : Space) :
    fderiv ℝ (Ψ u t w) (R.F (t,y,w)) (R.J t y w v) = fderiv ℝ (Φ D.a σ w) y v :=
  differential_comp (G := PhaseSpace w) (R.F_smooth (hu.window.subset ht) w)
    ((Ψ_smooth hu.smooth w).spatial ht) (fun x => hu.transport R ht x w) y v

/-- A comparison constant bounds the differential of the charts by `√(M C)`. -/
theorem Comparison.chart_bound {C : ℝ} (hC : D.Comparison I u C) (hI : I ⊆ Icc 0 B.L)
    (ht : t ∈ I) (w : Sphere) (x v : Space) :
    ‖fderiv ℝ (Ψ u t w) x v‖ ≤ √(B.M * C) * ‖v‖ := by
  have h₀ : 0 < C := zero_lt_one.trans_le hC.1
  have h₁ := (inv_mul_le_iff₀ h₀).mp (hC.2 t ht w x v).1
  have h₂ := mul_le_mul_of_nonneg_left (D.metric t (hI ht) x v).2 h₀.le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg B.M_pos.le h₀.le)]
  linarith

/-- The lower bound on the prefix of the given phase. -/
theorem Phase.lower_bound (hu : D.Phase σ I u) {C : ℝ} (hC : D.Comparison I u C)
    (R : D.Rays σ) (ht : t ∈ I) (y : Space) (w : Sphere) (v : Space) :
    B.lowerRate C * ‖v‖ ≤ ‖R.J t y w v‖ := by
  have hp : 0 < B.A₀ * √(B.M * C) := inv_pos.mp (B.lowerRate_pos hC.1)
  rw [NormalBounds.lowerRate,inv_mul_le_iff₀ hp,mul_assoc]
  refine (D.seed_differential σ w y v).1.trans (mul_le_mul_of_nonneg_left ?_ B.A₀_pos.le)
  rw [← hu.chart_differential R ht y w v]
  exact hC.chart_bound hu.window.subset ht w _ _

/-- Lemma `st:fd031-1:prefix-variation`. The increment may be zero, and the phase need not be
defined at the end of the prefix. -/
theorem Phase.prefix_variation {r C : ℝ} (hr : 0 < r) (hu : D.Phase σ (Ico 0 r) u)
    (hC : D.Comparison (Ico 0 r) u C) (R : D.Rays σ) {δ : ℝ} (hδ : δ ∈ Icc 0 (B.increment C))
    (hL : r + δ ≤ B.L) : R.Lower (r+δ) (B.lowerRate C / 2) := by
  intro t ht y w v
  have hd := B.lowerRate_pos hC.1
  by_cases hc : t < r
  · exact (mul_le_mul_of_nonneg_right (half_le_self hd.le) (norm_nonneg v)).trans
      (hu.lower_bound hC R ⟨ht.1,hc⟩ y w v)
  have hrt : r ≤ t := not_lt.mp hc
  have hD := B.D_pos
  have hδ' : B.D * δ ≤ B.lowerRate C / 2 := by
    have h := mul_le_mul_of_nonneg_left hδ.2 hD.le
    refine h.trans_eq ?_
    unfold NormalBounds.increment
    field_simp
  have hs : ∀ᶠ s in 𝓝[<] r,
      (B.lowerRate C / 2 - B.D * (r-s)) * ‖v‖ ≤ ‖R.J t y w v‖ := by
    filter_upwards [Ico_mem_nhdsLT hr] with s hs
    have h₁ := hu.lower_bound hC R hs y w v
    have hs' : s ∈ Icc 0 B.L := ⟨hs.1,hs.2.le.trans ((le_add_of_nonneg_right hδ.1).trans hL)⟩
    have h₂ := (R.J s y w - R.J t y w).le_of_opNorm_le
      (R.J_lipschitz hs' y w ⟨ht.1,ht.2.trans hL⟩) v
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hs.2.le.trans hrt))] at h₂
    have h₃ : ‖R.J s y w v‖ - ‖R.J t y w v‖ ≤ ‖(R.J s y w - R.J t y w) v‖ := norm_sub_norm_le _ _
    have h₄ : B.D * (t-s) ≤ B.lowerRate C / 2 + B.D * (r-s) := by
      have h := mul_le_mul_of_nonneg_left ht.2 hD.le
      rw [mul_add] at h
      rw [mul_sub,mul_sub]
      linarith
    have h₅ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg v)
    rw [sub_mul]
    rw [add_mul] at h₅
    have h₆ : B.lowerRate C * ‖v‖ = B.lowerRate C / 2 * ‖v‖ + B.lowerRate C / 2 * ‖v‖ := by ring
    linarith
  have hl : Tendsto (fun s => (B.lowerRate C / 2 - B.D * (r-s)) * ‖v‖) (𝓝[<] r)
      (𝓝 (B.lowerRate C / 2 * ‖v‖)) := by
    have hf : Continuous fun s => (B.lowerRate C / 2 - B.D * (r-s)) * ‖v‖ := by fun_prop
    have h := (hf.tendsto r).mono_left (nhdsWithin_le_nhds (s := Iio r))
    simpa using h
  exact le_of_tendsto hl hs

end NormalData
end Curvature.Optical
