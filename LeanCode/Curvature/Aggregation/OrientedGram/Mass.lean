import Curvature.Aggregation.KernelSum
import Curvature.Aggregation.OrientedGram.Directions

/-!
# Cap masses and the ordered kernel sum

Lemma `st:ff136-1:mass`. The squares of the masses `γ_ν` of a signed test add up to `‖h₀‖²`, the
kernel weights `W_o` are nonnegative and the same for both orders, and their sum over `𝒟` is at
most `C_RK ℰ` with the constant `C_RK = 28C_L/(1-2^{-1/6})` of `st:aggregation:schur-remainder`,
which depends on `c₀` and `c_*` alone.
-/

open MeasureTheory Set
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)

theorem kernelConstant_nonneg (c₀ c : ℝ) : 0 ≤ kernelConstant c₀ c :=
  div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)))

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace SignedTest

variable (t : SignedTest C κ)

/-- The masses add up to the square of the norm of the class. -/
theorem mass_sum : ∑ ν ∈ t.system.Γ, t.γ ν ^ 2 = ‖t.h₀.val‖ ^ 2 := by
  have h := t.system.γ_sum t.represents.datum
  rw [t.represents.norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)).mp h

theorem radius_eq (o : Sphere × Sphere) : t.radius o = scaledDistance t.j o.1 o.2 := by
  rw [PrefixClass.radius,scaledDistance,PrefixClass.Λ,Real.sqrt_eq_rpow]

/-- The kernel weights are nonnegative and unchanged under exchange of the order. -/
theorem weight_symm {o : Sphere × Sphere} (ho : o ∈ t.orders) :
    0 ≤ t.W o ∧ t.W o = t.W o.swap := by
  have hr : 1 ≤ t.radius o :=
    C.caps.one_le_r.trans ((t.orders_spec.1 o.1 o.2).mp ho).2.2.2
  refine ⟨mul_nonneg (t.spec.2.2.1.2.1 o) (commonKernel_pos t.j hr).le,?_⟩
  rw [W,W,t.radius_swap,E,E,Prod.fst_swap,Prod.snd_swap,mul_comm (t.γ o.1)]

/-- **Lemma** `st:ff136-1:mass`. The constant depends on `c₀` and `c_*` alone. -/
theorem masses : 0 ≤ kernelConstant C.caps.c₀ C.caps.c ∧
    ∑ ν ∈ t.system.Γ, t.γ ν ^ 2 = ‖t.h₀.val‖ ^ 2 ∧
    (∀ o ∈ t.orders, 0 ≤ t.W o ∧ t.W o = t.W o.swap) ∧
    ∑ o ∈ t.orders, t.W o ≤ kernelConstant C.caps.c₀ C.caps.c * t.energy := by
  refine ⟨kernelConstant_nonneg _ _,t.mass_sum,fun o ho => t.weight_symm ho,?_⟩
  obtain ⟨h₁,-,h₃,-⟩ := t.orders_spec
  have hr (o : Sphere × Sphere) (ho : o ∈ t.orders) :
      o.1 ≠ o.2 ∧ 1 ≤ scaledDistance t.j o.1 o.2 := by
    have h := (h₁ o.1 o.2).mp ho
    exact ⟨h.2.2.1,t.radius_eq o ▸ C.caps.one_le_r.trans h.2.2.2⟩
  have hΓ (ν : Sphere) (hν : ν ∈ t.system.Γ) (ν' : Sphere) (hν' : ν' ∈ t.system.Γ) (h : ν ≠ ν') :
      C.caps.c₀ * C.caps.c * ((2:ℝ)^t.j) ^ (-(1:ℝ)/2) ≤ ‖(ν : Space) - ν'‖ := by
    have h₂ := t.system.separated ν hν ν' hν' h
    rwa [Subtype.dist_eq,dist_eq_norm,CapConstants.δ,← mul_assoc] at h₂
  have h := (schur_remainder C.caps.c_mem.1 C.caps.c_mem.2 C.caps.c₀_mem.1 C.caps.c₀_mem.2 hΓ).2
    t.orders (fun o ho => ⟨(t.system.mem_centres.mp ((h₁ o.1 o.2).mp ho).1).1,
      (t.system.mem_centres.mp ((h₁ o.1 o.2).mp ho).2.1).1⟩) h₃ hr t.γ
    fun ν _ => t.system.γ_nonneg t.h ν
  calc ∑ o ∈ t.orders, t.W o
      = t.e ^ 2 * ∑ o ∈ t.orders, kernelEntry t.j o.1 o.2 * t.γ o.1 * t.γ o.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o ho => ?_
        rw [W,E,kernelEntry,if_pos (hr o ho),t.radius_eq]
        ring
    _ ≤ t.e ^ 2 * (kernelConstant C.caps.c₀ C.caps.c * ∑ ν ∈ t.system.Γ, t.γ ν ^ 2) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = kernelConstant C.caps.c₀ C.caps.c * t.energy := by
        rw [t.mass_sum,PrefixClass.energy]
        ring

end SignedTest

end Curvature.Aggregation
