import Curvature.Interpolation.Lower

/-!
# The quadratic K-functional

Definition 23.26. The square-root construction has exactly
the stated squared infimum even when the infimum is not attained.
Contractive inclusions give separated seminorms on the finite domain.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Interpolation

variable {𝕜 Z E F : Type*} [RCLike 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u v : Z} {r t : ℝ}

namespace Pair
variable (P : Pair 𝕜 Z E F)

theorem K_sq (hu : u ∈ P.total) (hr : 0 < r) :
    P.K r u ^ 2 = sInf {d : ℝ | ∃ x y, P.left x + P.right y = u ∧
        ‖x‖^2 + r^2 * ‖y‖^2 = d} := by
  let T := {d : ℝ | ∃ x y, P.left x + P.right y = u ∧ ‖x‖^2 + r^2 * ‖y‖^2 = d}
  have hb : BddBelow T := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,y,_,rfl⟩
    positivity
  have hn := P.K_nonneg r hu
  obtain ⟨x,y,he⟩ := P.mem_total.mp hu
  refine le_antisymm (le_csInf ⟨_,x,y,he,rfl⟩ ?_) ?_
  · rintro _ ⟨a,b,ha,rfl⟩
    rw [← cost_sq]
    exact pow_le_pow_left₀ hn (P.K_le hr ha) 2
  · refine (Real.sqrt_le_iff.mp (P.le_K hr hu ?_)).2
    intro a b ha
    rw [Real.sqrt_le_iff,cost_sq]
    exact ⟨cost_nonneg ..,csInf_le hb ⟨a,b,ha,rfl⟩⟩

theorem K_sq_minimum (hu : u ∈ P.total) (hr : 0 < r) {x : E} {y : F}
    (he : P.left x + P.right y = u)
    (hm : ∀ a b, P.left a + P.right b = u →
      ‖x‖^2 + r^2*‖y‖^2 ≤ ‖a‖^2 + r^2*‖b‖^2) :
    P.K r u ^ 2 = ‖x‖^2 + r^2*‖y‖^2 := by
  rw [P.K_sq hu hr]
  refine IsLeast.csInf_eq ⟨⟨x,y,he,rfl⟩,?_⟩
  rintro _ ⟨a,b,h,rfl⟩
  exact hm a b h

theorem seminorm_eq_zero {j : F →ₗ[𝕜] E} (hj : Function.Injective j)
    (hc : ∀ v, ‖j v‖ ≤ ‖v‖) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (x : (inclusion j hj).finite s) :
    (inclusion j hj).seminorm s x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    apply Subtype.ext
    apply separated hj hc hs
    rw [← seminorm_eq,hx,ENNReal.ofReal_zero]
  · rintro rfl
    exact map_zero _

end Pair
end Curvature.Interpolation
