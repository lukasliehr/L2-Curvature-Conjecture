import Curvature.Heat.Resolutions.Kernel

/-!
# Strong summation of the inhomogeneous heat resolution

For `st:heat-b:resolutions`, use the norm bound on arbitrary finite
sums and the error on the range of the resolvent. The result is a
`HasSum` over finite subsets in either coefficient field.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Heat.Profiles

open Profile (mass symbol)
open Initial.TensorBlocks (integralOp)

variable (p : Profiles)

theorem residual (E : Finset ℕ) : ‖(1:Symbol) - ∑ j ∈ E, p.h j‖ ≤ mass p.n + 1 := by
  rw [add_comm]
  exact (norm_sub_le _ _).trans (add_le_add ((Symbol.norm_le zero_le_one).mpr (by simp)) (p.norm_sum E))

theorem error_tendsto :
    Tendsto (fun J : ℕ => 2 * mass p.n * (4:ℝ)^(1-(J:ℤ))) atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4))
  simpa only [zpow_sub₀ (by norm_num : (4:ℝ) ≠ 0),zpow_one,zpow_natCast,
    div_eq_mul_inv,Function.comp_def,mul_zero] using (ht.const_mul 4).const_mul (2 * mass p.n)

section Operators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Algebra ℝ (E →L[𝕜] E)] (op : Symbol →ₐ[ℝ] (E →L[𝕜] E))
    (hn : ∀ g, ‖op g‖ ≤ ‖g‖) (hd : DenseRange (op coord))

include hn in
theorem error_estimate (x y : E) {s : Finset ℕ} {J : ℕ} (hs : Finset.range (J+1) ⊆ s) :
    ‖(∑ j ∈ s, p.H op j) x - x‖ ≤ (mass p.n + 1) * ‖x - op coord y‖ +
      2 * mass p.n * 4^(1-(J:ℤ)) * ‖y‖ := by
  have he := Bands.error_estimate op hn x y _ (p.residual s) (p.resolvent_error hs)
  rw [map_sum, dist_eq_norm] at he
  exact he

include hn hd in
theorem resolution (x : E) : HasSum (fun j => p.H op j x) x :=
  Bands.resolution op hn hd p.h (add_pos_of_nonneg_of_pos (Profile.mass_nonneg _) zero_lt_one)
    p.residual (fun _ _ hs => p.resolvent_error hs) p.error_tendsto x

include hn hd in
theorem partial_tendsto (x : E) :
    Tendsto (fun J : ℕ => op (symbol p.n ((J:ℤ)-1)) x) atTop (𝓝 x) := by
  have he := (p.resolution op hn hd x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simp_rw [← p.sum_H op, sum_apply]
  exact he

end Operators

attribute [local instance] InnerProductSpace.complexToReal

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem complex_sum (F : ClosedForm E V) (x : E) :
    HasSum (fun j => p.H F.op j x) x ∧
    Tendsto (fun J : ℕ => integralOp F p.n ((J:ℤ)-1) x) atTop (𝓝 x) := by
  have hd : DenseRange (F.op coord) := by rw [F.op_coord]; exact F.resolvent_dense
  rw [show (fun J : ℕ => integralOp F p.n ((J:ℤ)-1) x) =
    (fun J : ℕ => F.op (symbol p.n ((J:ℤ)-1)) x) by
      funext J; rw [F.profile_eq p.moments.profile]]
  exact ⟨p.resolution F.op F.norm_op_le hd x,p.partial_tendsto F.op F.norm_op_le hd x⟩

theorem real_sum {F : ClosedForm E V} (A : F.Conjugation) (x : A.ambient.fixed) :
    HasSum (fun j => p.H A.op j x) x ∧
    Tendsto (fun J : ℕ => A.flow.Q p.n ((J:ℤ)-1) x) atTop (𝓝 x) := by
  have hd : DenseRange (A.op coord) := by rw [A.op_coord]; exact A.resolvent_dense
  rw [show (fun J : ℕ => A.flow.Q p.n ((J:ℤ)-1) x) =
    (fun J : ℕ => A.op (symbol p.n ((J:ℤ)-1)) x) by
      funext J; rw [(A.low_high p.moments _).1]]
  exact ⟨p.resolution A.op A.norm_op_le hd x,p.partial_tendsto A.op A.norm_op_le hd x⟩

end Curvature.Heat.Profiles
