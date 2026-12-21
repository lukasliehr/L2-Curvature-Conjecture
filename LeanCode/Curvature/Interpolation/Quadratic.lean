import Curvature.Heat.NonnegativeSums
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Quadratic interpolation on an algebraic compatible pair

Definition 23.26 (`st:sharp-b:K-functional`). The original normed
spaces map injectively into an ambient vector space. No topology
on the latter is required. The inequalities involving infima
use only decompositions in the algebraic sum.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Interpolation

variable {𝕜 Z E F : Type*} [RCLike 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u v : Z} {r t : ℝ}

/-- Endpoints with their own norms and a common algebraic carrier. -/
structure Pair (𝕜 Z E F : Type*) [RCLike 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] where
  left : E →ₗ[𝕜] Z
  right : F →ₗ[𝕜] Z
  left_injective : Function.Injective left
  right_injective : Function.Injective right

namespace Pair

variable (P : Pair 𝕜 Z E F)

def total := LinearMap.range P.left ⊔ LinearMap.range P.right

theorem mem_total : u ∈ P.total ↔ ∃ x y, P.left x + P.right y = u := by
  rw [total,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,he⟩
    exact ⟨x,y,he⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩

def cost (r : ℝ) (x : E) (y : F) := √(‖x‖^2 + r^2 * ‖y‖^2)

theorem cost_nonneg (r : ℝ) (x : E) (y : F) : 0 ≤ cost r x y := Real.sqrt_nonneg _

theorem cost_sq (r : ℝ) (x : E) (y : F) :
    cost r x y ^ 2 = ‖x‖^2 + r^2 * ‖y‖^2 := Real.sq_sqrt (by positivity)

theorem cost_add (r : ℝ) (x x' : E) (y y' : F) :
    cost r (x+x') (y+y') ≤ cost r x y + cost r x' y' := by
  have hc : ‖x‖ * ‖x'‖ + r^2 * ‖y‖ * ‖y'‖ ≤ cost r x y * cost r x' y' := by
    apply le_of_sq_le_sq _ (mul_nonneg (cost_nonneg ..) (cost_nonneg ..))
    rw [mul_pow,cost_sq,cost_sq]
    nlinarith only [sq_nonneg (r * (‖x‖ * ‖y'‖ - ‖x'‖ * ‖y‖))]
  apply le_of_sq_le_sq _ (add_nonneg (cost_nonneg ..) (cost_nonneg ..))
  rw [cost_sq,add_sq,cost_sq,cost_sq]
  have hx := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x x') 2
  have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y y') 2)
    (sq_nonneg r)
  nlinarith only [hx,hy,hc]

theorem cost_smul (c : 𝕜) (r : ℝ) (x : E) (y : F) :
    cost r (c • x) (c • y) = ‖c‖ * cost r x y := by
  apply (sq_eq_sq₀ (cost_nonneg ..) (mul_nonneg (norm_nonneg _) (cost_nonneg ..))).mp
  simp only [cost_sq,norm_smul,mul_pow]
  ring

def costs (r : ℝ) (u : Z) := {a : ℝ | ∃ x y, P.left x + P.right y = u ∧ cost r x y = a}

def K (r : ℝ) (u : Z) := if 0 < r then sInf (P.costs r u) else 0

theorem costs_bdd (r : ℝ) (u : Z) : BddBelow (P.costs r u) := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,y,_,rfl⟩
  exact cost_nonneg ..

theorem le_K (hr : 0 < r) (hu : u ∈ P.total) {a : ℝ}
    (h : ∀ x y, P.left x + P.right y = u → a ≤ cost r x y) : a ≤ P.K r u := by
  obtain ⟨x,y,hxy⟩ := P.mem_total.mp hu
  rw [K,if_pos hr]
  refine le_csInf ⟨_,x,y,hxy,rfl⟩ ?_
  rintro _ ⟨w,z,he,rfl⟩
  exact h w z he

theorem K_le (hr : 0 < r) {x : E} {y : F} (he : P.left x + P.right y = u) :
    P.K r u ≤ cost r x y := by
  rw [K,if_pos hr]
  exact csInf_le (P.costs_bdd r u) ⟨x,y,he,rfl⟩

theorem K_nonneg (r : ℝ) (hu : u ∈ P.total) : 0 ≤ P.K r u := by
  by_cases hr : 0 < r
  · exact P.le_K hr hu (fun x y _ => cost_nonneg r x y)
  simp [K,hr]

@[simp] theorem K_zero (r : ℝ) : P.K r 0 = 0 := by
  by_cases hr : 0 < r
  · refine le_antisymm ?_ (P.K_nonneg r (P.total.zero_mem))
    exact (P.K_le hr (x := 0) (y := 0) (by simp)).trans (by simp [cost])
  simp [K,hr]

theorem K_mono (hu : u ∈ P.total) : Monotone (fun r => P.K r u) := by
  intro r t h
  by_cases hr : 0 < r
  · refine P.le_K (hr.trans_le h) hu (fun x y he => (P.K_le hr he).trans ?_)
    exact Real.sqrt_le_sqrt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le h _) (sq_nonneg _)))
  exact (if_neg hr : P.K r u = 0).trans_le (P.K_nonneg _ hu)

theorem K_measurable (hu : u ∈ P.total) : Measurable (fun r => P.K r u) :=
  (P.K_mono hu).measurable

theorem K_add (r : ℝ) (hu : u ∈ P.total) (hv : v ∈ P.total) :
    P.K r (u+v) ≤ P.K r u + P.K r v := by
  by_cases hr : 0 < r
  · rw [← sub_le_iff_le_add]
    refine P.le_K hr hu ?_
    intro x y he
    rw [sub_le_comm]
    refine P.le_K hr hv ?_
    intro z w he'
    rw [sub_le_iff_le_add,add_comm (cost r z w)]
    exact (P.K_le hr (x := x+z) (y := y+w) (by
      rw [map_add,map_add,add_add_add_comm,he,he'])).trans (cost_add ..)
  simp [K,hr]

theorem scale_le (r : ℝ) (hu : u ∈ P.total) {c : 𝕜} (hc : c ≠ 0) :
    P.K r (c • u) ≤ ‖c‖ * P.K r u := by
  by_cases hr : 0 < r
  · rw [mul_comm,← div_le_iff₀ (norm_pos_iff.mpr hc)]
    refine P.le_K hr hu fun x y he => ?_
    rw [div_le_iff₀ (norm_pos_iff.mpr hc),mul_comm,← cost_smul]
    exact P.K_le hr (by rw [map_smul,map_smul,← smul_add,he])
  simp [K,hr]

theorem K_smul (r : ℝ) (hu : u ∈ P.total) (c : 𝕜) :
    P.K r (c • u) = ‖c‖ * P.K r u := by
  by_cases hc : c = 0
  · simp [hc]
  refine le_antisymm (P.scale_le r hu hc) ?_
  have hh := P.scale_le r (P.total.smul_mem c hu) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc,norm_inv] at hh
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hh

end Pair
end Curvature.Interpolation
