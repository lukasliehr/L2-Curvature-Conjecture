import Curvature.Angular.CrossMap.Jacobian
import Curvature.AngularCutoff.Background
import Curvature.AngularCutoff.Translated.Profile
import Curvature.Measure.CoordinateDensity.Scalar
import Curvature.Measure.CoordinateDensity.Differential

/-!
# Translated cutoffs in transported graph labels

For Theorem `st:angular:fixed-cutoffs:construction`. The points of an initial graph of slope `K`
satisfy `|q| ≤ (1+K)|X(0,y)-x₀|` and the converse inequality for `q(y) = (y-y₀,f(y₀)-z₀)`. The rays
move by at most `√Λ`, so the radii give the core, the support and the nesting. The cutoffs depend
only on the graph and on the center. The direction `ω` of the TeX statement is `w` here.
-/

open Filter Metric Set MeasureTheory Module Manifold
open scoped ContDiff ENNReal Manifold Real RealInnerProductSpace Topology
noncomputable section

namespace Curvature.AngularCutoff.Translated

open Angular (Sphere Space planeAt planeAt_eq)
open CoordinateDensity (Comparable differentialLength)

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-! ### The radii -/

/-- The constant `J = max{K√Λ,1+K}`. -/
def comparison (K Λ : ℝ) : ℝ := max (K * √Λ) (1 + K)

/-- The radii `r₀ = 1` and `r_{m+1} = 2JR_m+D+1` with `R_m = J(r_m+D)` and `D = √Λ`. -/
def radius (K Λ : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => 2 * comparison K Λ * (comparison K Λ * (radius K Λ m + √Λ)) + √Λ + 1

/-- The label radii `R_m = J(r_m+D)`. -/
def labelRadius (K Λ : ℝ) (m : ℕ) : ℝ := comparison K Λ * (radius K Λ m + √Λ)

section Radii
variable {K Λ : ℝ} (hK : 1 ≤ K)
include hK

theorem comparison_ge : 2 ≤ comparison K Λ := (by linarith : 2 ≤ 1 + K).trans (le_max_right _ _)

theorem radius_step (m : ℕ) (h : 1 ≤ radius K Λ m) :
    radius K Λ m ≤ labelRadius K Λ m ∧ labelRadius K Λ m ≤ radius K Λ (m + 1) := by
  have hJ := comparison_ge (Λ := Λ) hK
  have hD := Real.sqrt_nonneg Λ
  have h₁ : radius K Λ m + √Λ ≤ labelRadius K Λ m :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  have h₂ : labelRadius K Λ m ≤ 2 * comparison K Λ * labelRadius K Λ m :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  have h₃ : radius K Λ (m + 1) = 2 * comparison K Λ * labelRadius K Λ m + √Λ + 1 := rfl
  exact ⟨by linarith,by linarith⟩

theorem one_le_radius (m : ℕ) : 1 ≤ radius K Λ m := by
  induction m with
  | zero => exact le_rfl
  | succ m h => exact h.trans ((radius_step hK m h).1.trans (radius_step hK m h).2)

/-- The radii increase and all label radii are at least one. -/
theorem radii : Monotone (radius K Λ) ∧ Monotone (labelRadius K Λ) ∧
    ∀ m, 1 ≤ radius K Λ m ∧ 1 ≤ labelRadius K Λ m := by
  have hr : Monotone (radius K Λ) := monotone_nat_of_le_succ fun m =>
    (radius_step hK m (one_le_radius hK m)).1.trans (radius_step hK m (one_le_radius hK m)).2
  exact ⟨hr,fun m k h => mul_le_mul_of_nonneg_left (add_le_add_left (hr h) _)
    (by linarith [comparison_ge (Λ := Λ) hK]),fun m => ⟨one_le_radius hK m,
      (one_le_radius hK m).trans (radius_step hK m (one_le_radius hK m)).1⟩⟩

end Radii

/-! ### The splitting and the graph -/

variable {w : Sphere}

theorem split_norm (u : planeAt w) (s : ℝ) : ‖u.val + s • w.val‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 := by
  have h : ⟪u.val,w.val⟫ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left
    (𝕜 := ℝ)).mp ((planeAt_eq w).le u.property)
  rw [norm_add_sq_real,real_inner_smul_right,h,norm_smul,norm_eq_of_mem_sphere w,mul_one,
    Real.norm_eq_abs,sq_abs,Submodule.coe_norm]
  ring

theorem le_split (u : planeAt w) (s : ℝ) : ‖u‖ ≤ ‖u.val + s • w.val‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [split_norm]
    exact le_add_of_nonneg_right (sq_nonneg s))

/-- The height `z₀` of the point `x₀ = y₀+z₀w`. -/
def height (w : Sphere) (x : Space) : ℝ := ⟪w.val,x⟫

theorem horizontal_mem (w : Sphere) (x : Space) : x - height w x • w.val ∈ planeAt w := by
  rw [planeAt_eq]
  refine (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).mpr ?_
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere w]
  change height w x - height w x * 1 ^ 2 = 0
  ring

variable (e : Plane ≃ₗᵢ[ℝ] planeAt w) (f : Plane → ℝ) (x₀ : Space)

/-- The label `y₀` of the point `x₀ = y₀+z₀w`. -/
def foot : Plane := e.symm ⟨_,horizontal_mem w x₀⟩

theorem splitting : (e (foot e x₀)).val + height w x₀ • w.val = x₀ := by
  rw [foot,e.apply_symm_apply]
  exact sub_add_cancel _ _

/-- The initial graph `X(0,y) = y+f(y)w`. -/
def graph (y : Plane) : Space := (e y).val + f y • w.val

/-- The cutoff `ϑ_m(y) = β(|q(y)|²/R_m²)`, where `q(y) = (y-y₀,f(y₀)-z₀)` has the length
`|q(y)|² = |y-y₀|²+(f(y₀)-z₀)²`. -/
def graphCutoff (K Λ : ℝ) (m : ℕ) : Plane → ℝ :=
  cutoff (foot e x₀) (f (foot e x₀) - height w x₀) (labelRadius K Λ m)

/-- The ambient cutoff `ϑ_x(x) = β(|x-x₀|²/r₄²)`. -/
def ambientCutoff (K Λ : ℝ) : Space → ℝ := fun x => beta (‖x - x₀‖ ^ 2 / radius K Λ 4 ^ 2)

theorem ambient_eq (K Λ : ℝ) : ambientCutoff x₀ K Λ = cutoff x₀ 0 (radius K Λ 4) :=
  funext fun x => by rw [ambientCutoff,cutoff,argument,zero_pow two_ne_zero,add_zero]

variable {e f x₀} {K Λ : ℝ}

/-- The vectors `q(y)` and `X(0,y)-x₀` have comparable lengths. -/
theorem comparison_bounds (hf : Differentiable ℝ f) (hK : ∀ y, ‖fderiv ℝ f y‖ ≤ K) (y : Plane) :
    √(‖y - foot e x₀‖ ^ 2 + (f (foot e x₀) - height w x₀) ^ 2) ≤
        (1 + K) * ‖graph e f y - x₀‖ ∧
      ‖graph e f y - x₀‖ ≤
        (1 + K) * √(‖y - foot e x₀‖ ^ 2 + (f (foot e x₀) - height w x₀) ^ 2) := by
  set y₀ := foot e x₀
  let u : planeAt w := e (y - y₀)
  have hu : ‖u‖ = ‖y - y₀‖ := e.norm_map _
  let p : Space := u.val + (f y - height w x₀) • w.val
  let q : Space := u.val + (f y₀ - height w x₀) • w.val
  have hp : graph e f y - x₀ = p := by
    have h : u.val = (e y).val - (e y₀).val := by
      change (e (y - y₀)).val = _
      rw [map_sub,Submodule.coe_sub]
    change (e y).val + f y • w.val - x₀ = u.val + (f y - height w x₀) • w.val
    conv_lhs => rw [← splitting e x₀]
    rw [h,sub_smul]
    change _ - ((e y₀).val + _) = _
    abel
  have hq : √(‖y - y₀‖ ^ 2 + (f y₀ - height w x₀) ^ 2) = ‖q‖ := by
    rw [← hu,← split_norm,Real.sqrt_sq (norm_nonneg _)]
  have hd : ‖p - q‖ ≤ K * ‖y - y₀‖ := by
    have h : p - q = (f y - f y₀) • w.val := by
      change u.val + _ - (u.val + _) = _
      rw [add_sub_add_left_eq_sub,← sub_smul,sub_sub_sub_cancel_right]
    rw [h,norm_smul,norm_eq_of_mem_sphere w,mul_one]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z _ => hK z)
      (mem_univ _) (mem_univ _)
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have h₁ : K * ‖y - y₀‖ ≤ K * ‖p‖ := mul_le_mul_of_nonneg_left (hu ▸ le_split u _) hK₀
  have h₂ : K * ‖y - y₀‖ ≤ K * ‖q‖ := mul_le_mul_of_nonneg_left (hu ▸ le_split u _) hK₀
  rw [hp,hq]
  constructor
  · have := norm_sub_norm_le q p
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_norm_le p q
    linarith

section Labels
variable (hK : 1 ≤ K) (hf : Differentiable ℝ f) (hd : ∀ y, ‖fderiv ℝ f y‖ ≤ K)
  {y : Plane} {x : Space} {m : ℕ}
include hK hf hd

/-- A point near the initial graph point of `y` and within `r_m` of `x₀` forces `ϑ_m(y) = 1`. -/
theorem core (hx : ‖x - graph e f y‖ ≤ √Λ) (h : ‖x - x₀‖ ≤ radius K Λ m) :
    graphCutoff e f x₀ K Λ m y = 1 := by
  have hR : 0 < labelRadius K Λ m := zero_lt_one.trans_le ((radii hK).2.2 m).2
  have h₁ : ‖graph e f y - x₀‖ ≤ radius K Λ m + √Λ := by
    have := norm_sub_le_norm_sub_add_norm_sub (graph e f y) x x₀
    rw [norm_sub_rev (graph e f y) x] at this
    linarith
  have h₂ := ((comparison_bounds hf hd y).1.trans (mul_le_mul_of_nonneg_left h₁
    (by linarith))).trans (mul_le_mul_of_nonneg_right (le_max_right (K * √Λ) (1 + K))
      ((norm_nonneg _).trans h₁))
  exact cutoff_one hR ((Real.sqrt_le_left hR.le).mp h₂)

/-- On the support of `ϑ_m` such a point is within `r_{m+1}-1` of `x₀`. -/
theorem support_near (hy : y ∈ tsupport (graphCutoff e f x₀ K Λ m))
    (hx : ‖x - graph e f y‖ ≤ √Λ) : ‖x - x₀‖ ≤ radius K Λ (m + 1) - 1 := by
  have hR : 0 < labelRadius K Λ m := zero_lt_one.trans_le ((radii hK).2.2 m).2
  have h₁ := (Real.sqrt_le_left (by positivity)).mpr (cutoff_support hR hy)
  have h₂ := ((comparison_bounds hf hd y).2.trans (mul_le_mul_of_nonneg_left h₁
    (by linarith))).trans (mul_le_mul_of_nonneg_right (le_max_right (K * √Λ) (1 + K))
      (by positivity))
  have h₃ : radius K Λ (m + 1) = 2 * comparison K Λ * labelRadius K Λ m + √Λ + 1 := rfl
  have h₄ : max (K * √Λ) (1 + K) * (2 * labelRadius K Λ m) =
    2 * comparison K Λ * labelRadius K Λ m := by rw [comparison]; ring
  have := norm_sub_le_norm_sub_add_norm_sub x (graph e f y) x₀
  linarith

end Labels

end Curvature.AngularCutoff.Translated
