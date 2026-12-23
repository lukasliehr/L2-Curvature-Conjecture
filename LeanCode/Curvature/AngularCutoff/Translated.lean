import Curvature.AngularCutoff.Translated.Graph

/-!
# Uniform translated cutoffs in transported graph labels

Theorem `st:angular:fixed-cutoffs:construction`. The four graph cutoffs and the ambient cutoff have
the stated cores, supports and nesting. Their derivative bounds and the measures of their supports
depend only on `K`, `Λ` and the profile. The cutoffs are defined by the initial graph and the center
alone, and all statements hold at each time separately, so they restrict to subintervals.
-/

open Filter Metric Set MeasureTheory Module Manifold
open scoped ContDiff ENNReal Manifold Real RealInnerProductSpace Topology
noncomputable section

namespace Curvature.AngularCutoff.Translated

open Angular (Sphere Space planeAt)
open CoordinateDensity (Comparable differentialLength)

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {K Λ : ℝ} {w : Sphere} {e : Plane ≃ₗᵢ[ℝ] planeAt w} {f : Plane → ℝ} {x₀ : Space}

/-! ### Measures of the supports -/

theorem label_area (hK : 1 ≤ K) (m : ℕ) : volume (tsupport (graphCutoff e f x₀ K Λ m)) ≤
    ENNReal.ofReal (4 * π * labelRadius K Λ m ^ 2) := by
  have hR : 0 < labelRadius K Λ m := zero_lt_one.trans_le ((radii hK).2.2 m).2
  refine (measure_mono (cutoff_ball hR)).trans_eq ?_
  rw [(Background.ball_volumes _ _ (0:Space)).1,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The area `dA = j dy` of the support for a density `j ≤ K`. -/
theorem face_area (hK : 1 ≤ K) (m : ℕ) {j : Plane → ℝ} (hj : ∀ y, j y ≤ K) :
    (volume.withDensity fun y => ENNReal.ofReal (j y)) (tsupport (graphCutoff e f x₀ K Λ m)) ≤
      ENNReal.ofReal (4 * π * K * labelRadius K Λ m ^ 2) := by
  have h : (volume.withDensity fun y : Plane => ENNReal.ofReal (j y)) ≤
      ENNReal.ofReal K • volume := by
    rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun y => ENNReal.ofReal_le_ofReal (hj y))
  refine (Measure.le_iff'.mp h _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul]
  refine (mul_le_mul_right (label_area hK m) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-! ### The graph cutoffs -/

/-- The four graph cutoffs. The points `X(t,y)` start on the graph `y+f(y)w` of slope at most `K`
and move by at most `√Λ`. If some `X(t,y)` is within `r_m` of `x₀`, then `ϑ_m(y) = 1`. On the
support of `ϑ_m` every `X(t,y)` is within `r_{m+1}-1` of `x₀` and the next cutoff is one. -/
theorem graph_cutoffs {S : ℝ} (hK : 1 ≤ K) (hf : Differentiable ℝ f)
    (hd : ∀ y, ‖fderiv ℝ f y‖ ≤ K) {X : ℝ → Plane → Space}
    (h₀ : ∀ y, X 0 y = (e y).val + f y • w.val)
    (hX : ∀ t ∈ Icc 0 S, ∀ y, ‖X t y - X 0 y‖ ≤ √Λ) (x₀ : Space) (m : ℕ) :
    ContDiff ℝ ∞ (graphCutoff e f x₀ K Λ m) ∧
    HasCompactSupport (graphCutoff e f x₀ K Λ m) ∧
    (∀ y, graphCutoff e f x₀ K Λ m y ∈ Icc (0:ℝ) 1) ∧
    (∀ t ∈ Icc 0 S, ∀ y, ‖X t y - x₀‖ ≤ radius K Λ m → graphCutoff e f x₀ K Λ m y = 1) ∧
    (∀ y ∈ tsupport (graphCutoff e f x₀ K Λ m),
      (∀ t ∈ Icc 0 S, ‖X t y - x₀‖ ≤ radius K Λ (m + 1) - 1) ∧
        graphCutoff e f x₀ K Λ (m + 1) y = 1) ∧
    (∀ y, ‖fderiv ℝ (graphCutoff e f x₀ K Λ m) y‖ ≤ 4 * firstSup / labelRadius K Λ m ∧
      ‖fderiv ℝ (fderiv ℝ (graphCutoff e f x₀ K Λ m)) y‖ ≤
        (16 * secondSup + 2 * firstSup) / labelRadius K Λ m ^ 2) ∧
    volume (tsupport (graphCutoff e f x₀ K Λ m)) ≤
      ENNReal.ofReal (4 * π * labelRadius K Λ m ^ 2) ∧
    ∀ j : Plane → ℝ, (∀ y, j y ≤ K) →
      (volume.withDensity fun y => ENNReal.ofReal (j y))
        (tsupport (graphCutoff e f x₀ K Λ m)) ≤
          ENNReal.ofReal (4 * π * K * labelRadius K Λ m ^ 2) := by
  have hR : 0 < labelRadius K Λ m := zero_lt_one.trans_le ((radii hK).2.2 m).2
  have hx {t : ℝ} (ht : t ∈ Icc 0 S) (y : Plane) : ‖X t y - graph e f y‖ ≤ √Λ := by
    rw [show graph e f y = X 0 y from (h₀ y).symm]
    exact hX t ht y
  have hg (y : Plane) : ‖graph e f y - graph e f y‖ ≤ √Λ := by
    rw [sub_self,norm_zero]
    exact Real.sqrt_nonneg _
  refine ⟨cutoff_smooth _ _ _,cutoff_compact hR,cutoff_mem _ _ _,
    fun t ht y h => core hK hf hd (hx ht y) h,fun y hy => ⟨fun t ht =>
      support_near hK hf hd hy (hx ht y),core hK hf hd (hg y) ?_⟩,
    fun y => ⟨first_bound hR y,second_bound hR y⟩,label_area hK m,fun j hj => face_area hK m hj⟩
  exact (support_near hK hf hd hy (hg y)).trans (sub_le_self _ zero_le_one)

/-- A constant for the four graph cutoffs, which depends only on `K`, `Λ` and the profile. -/
def graphConstant (K Λ : ℝ) : ℝ :=
  1 + 6 * firstSup + 16 * secondSup + 4 * π * K * labelRadius K Λ 3 ^ 2

/-- The `W^{2,∞}` norms and both support measures of the four cutoffs have one common bound. -/
theorem graph_uniform (hK : 1 ≤ K) {m : ℕ} (hm : m ≤ 3) :
    (∀ y, |graphCutoff e f x₀ K Λ m y| + ‖fderiv ℝ (graphCutoff e f x₀ K Λ m) y‖ +
      ‖fderiv ℝ (fderiv ℝ (graphCutoff e f x₀ K Λ m)) y‖ ≤ graphConstant K Λ) ∧
    volume (tsupport (graphCutoff e f x₀ K Λ m)) ≤ ENNReal.ofReal (graphConstant K Λ) ∧
    ∀ j : Plane → ℝ, (∀ y, j y ≤ K) →
      (volume.withDensity fun y => ENNReal.ofReal (j y))
        (tsupport (graphCutoff e f x₀ K Λ m)) ≤ ENNReal.ofReal (graphConstant K Λ) := by
  have hR := ((radii (Λ := Λ) hK).2.2 m).2
  have hR₀ : 0 < labelRadius K Λ m := zero_lt_one.trans_le hR
  have h₁ := first_nonneg
  have h₂ := second_nonneg
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have ha : 4 * π * K * labelRadius K Λ m ^ 2 ≤ 4 * π * K * labelRadius K Λ 3 ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀.le ((radii hK).2.1 hm) 2) (by positivity)
  have hb : 4 * π * labelRadius K Λ m ^ 2 ≤ 4 * π * K * labelRadius K Λ m ^ 2 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hK) (sq_nonneg _)
  have hc : 0 ≤ 4 * π * K * labelRadius K Λ 3 ^ 2 := by positivity
  refine ⟨fun y => ?_,(label_area hK m).trans (ENNReal.ofReal_le_ofReal ?_),fun j hj =>
    (face_area hK m hj).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hm := cutoff_mem (foot e x₀) (f (foot e x₀) - height w x₀) (labelRadius K Λ m) y
    have b₀ : |graphCutoff e f x₀ K Λ m y| ≤ 1 := (abs_of_nonneg hm.1).trans_le hm.2
    have b₁ : ‖fderiv ℝ (graphCutoff e f x₀ K Λ m) y‖ ≤ 4 * firstSup :=
      (first_bound hR₀ y).trans (div_le_self (by linarith) hR)
    have b₂ : ‖fderiv ℝ (fderiv ℝ (graphCutoff e f x₀ K Λ m)) y‖ ≤
        16 * secondSup + 2 * firstSup :=
      (second_bound hR₀ y).trans (div_le_self (by linarith) (one_le_pow₀ hR))
    rw [graphConstant]
    linarith
  · rw [graphConstant]
    linarith
  · rw [graphConstant]
    linarith

/-! ### The ambient cutoff -/

theorem covector_sum (α : Space →L[ℝ] ℝ) : ∑ i, ‖α (Sobolev.axis i)‖ ^ 2 = ‖α‖ ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_norm_inner_left
    ((InnerProductSpace.toDual ℝ Space).symm α)
  rw [LinearIsometryEquiv.norm_map] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [InnerProductSpace.toDual_symm_apply,EuclideanSpace.basisFun_apply]
  rfl

/-- The ambient cutoff. Its core and support are the balls of radii `r₄` and `2r₄`. For every slice
metric `Λ⁻¹I ≤ g ≤ ΛI` its gradient has metric length at most `4√ΛM₁/r₄` and the volume of its
support is at most `(32π/3)Λ^{3/2}r₄³`. -/
theorem ambient_cutoff (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (x₀ : Space) :
    ContDiff ℝ ∞ (ambientCutoff x₀ K Λ) ∧ HasCompactSupport (ambientCutoff x₀ K Λ) ∧
    (∀ x, ambientCutoff x₀ K Λ x ∈ Icc (0:ℝ) 1) ∧
    (∀ x, ‖x - x₀‖ ≤ radius K Λ 4 → ambientCutoff x₀ K Λ x = 1) ∧
    (∀ x ∈ tsupport (ambientCutoff x₀ K Λ), ‖x - x₀‖ ≤ 2 * radius K Λ 4) ∧
    ∀ (g : BilinearField (𝓡 3) Space) (hg : IsRiemannian (𝓡 3) g), Comparable (d := 3) g Λ →
      (∀ x, differentialLength g (ambientCutoff x₀ K Λ) x ≤
        4 * √Λ * firstSup / radius K Λ 4) ∧
      hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)
        (tsupport (ambientCutoff x₀ K Λ)) ≤
          ENNReal.ofReal (32 * π / 3 * Λ ^ (3 / 2 : ℝ) * radius K Λ 4 ^ 3) := by
  have hr : 0 < radius K Λ 4 := zero_lt_one.trans_le (one_le_radius hK 4)
  have hs : tsupport (cutoff x₀ 0 (radius K Λ 4)) ⊆ closedBall x₀ (2 * radius K Λ 4) :=
    cutoff_ball hr
  rw [ambient_eq]
  refine ⟨cutoff_smooth _ _ _,cutoff_compact hr,cutoff_mem _ _ _,fun x hx => cutoff_one hr ?_,
    fun x hx => mem_closedBall_iff_norm.mp (hs hx),fun g hg hb => ⟨fun x => ?_,?_⟩⟩
  · rw [zero_pow two_ne_zero,add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  · have he : mvfderiv (𝓡 3) (cutoff x₀ 0 (radius K Λ 4)) x =
        fderiv ℝ (cutoff x₀ 0 (radius K Λ 4)) x := mfderiv_eq_fderiv
    have h := (CoordinateDensity.covector_bounds (d := 3) hg hΛ hb x
      (fderiv ℝ (cutoff x₀ 0 (radius K Λ 4)) x)).2
    rw [covector_sum] at h
    have hB : 0 ≤ 4 * firstSup / radius K Λ 4 :=
      div_nonneg (mul_nonneg (by norm_num) first_nonneg) hr.le
    have h₁ : differentialLength g (cutoff x₀ 0 (radius K Λ 4)) x ≤
        √(Λ * (4 * firstSup / radius K Λ 4) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [he]
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (first_bound hr x) 2) (by linarith))
    refine h₁.trans_eq ?_
    rw [Real.sqrt_mul (by linarith),Real.sqrt_sq hB]
    ring
  · have hm := CoordinateDensity.measure_le (d := 3) hg.symm hΛ hb
    rw [CoordinateDensity.measure,← CoordinateDensity.volume_eq hg] at hm
    refine (Measure.le_iff'.mp hm _).trans ?_
    rw [Measure.smul_apply,smul_eq_mul]
    refine (mul_le_mul_right (measure_mono hs) _).trans_eq ?_
    rw [(Background.ball_volumes _ (0:Plane) _).2.1,← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring

end Curvature.AngularCutoff.Translated
