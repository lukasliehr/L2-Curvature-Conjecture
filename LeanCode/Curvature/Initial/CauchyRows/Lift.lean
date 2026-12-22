import Curvature.Initial.CauchyRows.Bounds

/-!
# Lifting the restriction of the row map

The row bounds in `st:fd091-1:rows` require a bijection on the
first-order subspaces. Its continuity in both directions follows
from the two pairs of norm estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.CauchyRows
open Parabolic.Graph (Field)
open FIO (Scalar H G H₁ X₁)
open FIO.Weights (base)
open Inversion (Inputs Data Seed values derivatives initial)
open Sobolev (Hs)

theorem values_injective : Function.Injective values := by
  intro x y he
  exact PiLp.ext fun i => Hs.physical_injective zero_le_one (congrArg (fun z : G => z i) he)

set_option maxHeartbeats 650000 in
theorem lift_first {B : ℝ} (hB : 0 ≤ B) (A : H →L[ℂ] G)
    (hbij : Set.BijOn A (Set.range FIO.value) (Set.range values))
    (hf : ∀ x, ‖A x‖ ≤ B * ‖x‖)
    (h₁ : ∀ x y, values y = A (FIO.value x) →
      ‖derivatives y‖ ≤ B * ‖FIO.radius x‖) :
    ∃ T : X₁ ≃L[ℂ] H₁, ∀ x, values (T x) = A (FIO.value x) := by
  have he (x : X₁) : ∃ y, values y = A (FIO.value x) := hbij.mapsTo (mem_range_self _)
  choose f h using he
  let L : X₁ →ₗ[ℂ] H₁ := {
    toFun := f
    map_add' := fun x y => values_injective (by rw [h,map_add,map_add,map_add,h,h])
    map_smul' := fun c x => values_injective (by rw [h,map_smul,map_smul,map_smul,h]; rfl) }
  have hn (x : X₁) : ‖L x‖ ≤ B * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    change ‖f x‖^2 ≤ _
    rw [Inversion.target_sq,h,mul_pow,FIO.graph_norm,mul_add,← mul_pow,← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (h₁ _ _ (h x)) 2)
  let T := L.mkContinuous B hn
  have hi : Function.Injective T := by
    intro x y hxy
    apply FIO.value_injective
    apply hbij.injOn (mem_range_self _) (mem_range_self _)
    exact (h x).symm.trans ((congrArg values hxy).trans (h y))
  have hs : Function.Surjective T := by
    intro y
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := hbij.surjOn (mem_range_self y)
    exact ⟨x,values_injective ((h x).trans hx)⟩
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),h⟩

namespace Rows

variable {g gbar : Field} {u : Seed} {R₀ B : ℝ} {D : Data g gbar u R₀}

/-- A constructor using just the literal two domain bijections,
agreement on the core, and the forward and inverse norm bounds.
The inverse estimates are stated on the graphs of the bijections. -/
def ofBounds (hB : 1 ≤ B) (A : H →L[ℂ] G) (hb : Function.Bijective A)
    (hbij : Set.BijOn A (Set.range FIO.value) (Set.range values))
    (hr : ∀ h : Inputs, A (base h) 0 = (initial D h).1 ∧
      ⇑(A (base h) 1) =ᵐ[volume] (initial D h).2.val)
    (hf : ∀ x, ‖A x‖ ≤ B * ‖x‖) (hi : ∀ x, ‖x‖ ≤ B * ‖A x‖)
    (hf₁ : ∀ x y, values y = A (FIO.value x) →
      ‖derivatives y‖ ≤ B * ‖FIO.radius x‖)
    (hi₁ : ∀ x y, values y = A (FIO.value x) →
      ‖FIO.radius x‖ ≤ B * ‖derivatives y‖) : Rows D B :=
  let T := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)
  let F := lift_first (zero_le_one.trans hB) A hbij hf hf₁
  ⟨hB,T,F.choose,F.choose_spec,hr,hf,
    fun y => (hi (T.symm y)).trans_eq (congrArg (fun z : G => B * ‖z‖) (T.apply_symm_apply y)),
    fun x => hf₁ _ _ (F.choose_spec x),fun y => hi₁ _ _
      ((congrArg values (F.choose.apply_symm_apply y).symm).trans (F.choose_spec _))⟩

end Rows
end Curvature.Initial.CauchyRows
