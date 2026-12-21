import Curvature.WaveAtlas.Restricted.Translation
import Curvature.Harmonic.ChartBounds.Ordered

/-!
# Ellipticity all the way to the inner edge of the exterior

The old translated charts cover the entire exterior, including
points inside the band of admissible centers. The restricted
atlas therefore retains the old pointwise comparison constant.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X metricMatrix)
open Weighted (exterior)
open Weighted.TensorChange (Comparable)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {r R H Λ : ℝ} {N N₁ : ℕ}
    {L : Layout Y r R N} {E : Layout Y r H N₁} {g : BilinearField S Y}

theorem centered (hr : 0 < r) (hR : 1 ≤ R) {x : X} (hx : R < ‖x‖) :
    ∃ p : Center r R, x-p.val ∈ ball (0:X) (2*r) := by
  by_cases h : R+2*r ≤ ‖x‖
  · exact ⟨⟨x,h⟩,by simp [hr]⟩
  let a := (R+2*r)/‖x‖
  have hp : 0 < ‖x‖ := by linarith
  have ha : 1 ≤ a := (one_le_div hp).mpr (le_of_not_ge h)
  have he : a * ‖x‖ = R+2*r := div_mul_cancel₀ _ hp.ne'
  have hn : ‖a • x‖ = R+2*r := by
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans ha),he]
  refine ⟨⟨a • x,hn.ge⟩,mem_ball_zero_iff.mpr ?_⟩
  change ‖x - a • x‖ < 2*r
  rw [norm_sub_rev,show a • x - x = (a-1) • x from by rw [sub_smul,one_smul],
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha),sub_mul,one_mul,he]
  linarith

namespace Layout.Controlled

variable (h : L.Controlled g Λ)
include h

theorem end_comparison {x : X} (hx : x ∈ L.Φ.target) :
    Comparable (metricMatrix L.Φ g x) Λ⁻¹ Λ := by
  obtain ⟨p,hp⟩ := centered L.r_mem.1 L.R_ge (show R < ‖x‖ from L.end_target.le hx)
  have he : Comparable (metricMatrix (L.translated p) g (x - p.val)) Λ⁻¹ Λ :=
    h.comparison (.inr p) _ hp
  rwa [L.translated_matrix p hp g,sub_add_cancel] at he

theorem patch_comparison (i : L.Patches) {x : X} (hx : x ∈ (L.θ i).target) :
    Comparable (metricMatrix (L.θ i) g x) Λ⁻¹ Λ := by
  cases i with
  | none => exact h.end_comparison hx
  | some i => exact h.comparison (.inl i.val) x hx

theorem chart_comparison (i : L.Patches) : Harmonic.Comparison g (L.θ i) Λ := by
  intro x hx v
  rw [← Harmonic.metric_quadratic]
  exact h.patch_comparison i hx v

omit [IsManifold S ∞ Y] in
theorem increase {Λ' : ℝ} (he : Λ ≤ Λ') : L.Controlled g Λ' := by
  refine ⟨h.lower.trans he,fun i x hx v => ?_⟩
  have hΛ := zero_lt_one.trans_le h.lower
  have h₁ := (inv_le_inv₀ (hΛ.trans_le he) hΛ).mpr he
  obtain ⟨hl,hu⟩ := h.comparison i x hx v
  exact ⟨(mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))⟩

theorem restricted (he : Enlargement L E) : E.Controlled g Λ := by
  refine ⟨h.lower,?_⟩
  rintro (i|p) x hx
  · obtain ⟨j,hj⟩ := he.core_restriction i
    change Comparable (metricMatrix (E.φ i) g x) _ _
    rw [hj.matrix g hx]
    exact h.comparison j x ((L.chart_target j).symm.le ((E.core_target i).le hx))
  · have hm := E.shifted p x hx
    have hu : x + p.val ∈ L.Φ.target := by
      rw [L.end_target]
      exact lt_trans (show R < H by linarith [he.large]) (show H < ‖x+p.val‖ from E.end_target.le hm)
    change Comparable (metricMatrix (E.translated p) g x) _ _
    rw [E.translated_matrix p hx g,he.end_restriction.matrix g hm]
    exact h.end_comparison hu

theorem chart_value (hg : IsRiemannian S g) (i : Index r R N) {x : X}
    (hx : x ∈ (L.chart i).target) : ‖deviation (L.chart i) g x‖ ≤ 3*(Λ+1) := by
  have hc : Harmonic.Comparison g (L.chart i) Λ := by
    intro y hy v
    rw [← Harmonic.metric_quadratic]
    exact h.comparison i _ hy v
  have hh : ‖(1 : Einstein.Mat 3)‖ = √3 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [frobenius_norm_sq,Real.sq_sqrt (by norm_num)]
    simp [Matrix.one_apply]
  have hs : √3 ≤ 3 := by norm_num [Real.sqrt_le_iff]
  rw [deviation,Weighted.ExteriorMetric.norm_deviation]
  refine (norm_sub_le ..).trans ?_
  rw [hh]
  exact (add_le_add (Harmonic.norm_metricMatrix_le hg (L.chart_atlas i) h.lower hc hx)
    le_rfl).trans (by
      rw [mul_add,mul_one]
      exact add_le_add
        (mul_le_mul_of_nonneg_right hs (zero_le_one.trans h.lower)) hs)

end Layout.Controlled
end Curvature.WaveAtlas
