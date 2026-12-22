import Curvature.Initial.Structure.NormalDerivatives.Estimate

/-!
# Lapse Hessian slots on a regular level

For `st:fd067-2:lapse-recovery`, separate the two tangent slots
and the mixed normal slot. All lengths are evaluated in the same
orthonormal ambient frame. No second normal derivative of the lapse
appears in the reconstruction.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LapseRecovery.Intrinsic
open LocalLevels
open LocalLevels.Data.NormalDerivatives

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : LocalLevels.Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "T" => TangentSpace I p
local notation "N" => LocalLevels.normal g u
local notation "a" => LocalLevels.lapse g u
local notation "v" => LocalLevels.dP g u (LocalLevels.lapse g u)
local notation "P" => proj g u p

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def dq (g : BilinearField I M) (u : M → ℝ) (p : M) (fr : Basis (Fin 3) ℝ (TangentSpace I p)) :=
  length fun i => mvfderiv I (q g u) p (proj g u p (fr i))

def d2a (p : M) (fr : Basis (Fin 3) ℝ (TangentSpace I p)) :=
  length fun z : R2 => D.covV p (proj g u p (fr z.1)) (proj g u p (fr z.2))

def dv (p : M) (fr : Basis (Fin 3) ℝ (TangentSpace I p)) :=
  length fun z : R2 => D.covV p (fr z.1) (fr z.2)

private theorem from_entries {ι : Type*} [Fintype ι] (A : ι → ℝ) {c : ℝ}
    (h : ∀ i, |A i| ≤ c) : length A ≤ Fintype.card ι * c := by
  have he := LocalLevels.Data.NormalDerivatives.compare A (fun _ => 0)
    (c := c) (fun i => by rw [sub_zero]; exact h i)
  have hz : length (fun _ : ι => 0) = 0 := norm_zero
  rwa [hz,zero_add] at he

theorem hessian (hp : p ∈ U) (X Y : T) :
    D.covV p (P X) (P Y) =
      D.lapseHessian p (P X) (P Y) - q g u p * D.theta p X Y := by
  rw [D.covV_projected hp,D.proj_idem hp,((D.normal_iff hp _).mpr (D.proj_tangent hp Y))]
  have he : D.theta p X (P Y) = D.theta p X Y := by
    rw [proj_apply,map_sub,map_smul,D.theta_normal_right hp,smul_zero,sub_zero]
  rw [he,mul_zero,sub_zero]

theorem mixed (hp : p ∈ U) (X : T) :
    D.lapseHessian p (P X) (N p) =
      mvfderiv I (q g u) p (P X) - D.theta p (v p) X := by
  rw [D.d_q hp]
  have he : D.theta p (v p) (P X) = D.theta p (v p) X := by
    rw [proj_apply,map_sub,map_smul,D.theta_normal_right hp,smul_zero,sub_zero]
  rw [he,add_sub_cancel_right]

theorem assemble (hp : p ∈ U) (X Y : T) :
    D.lapseHessian p (P X) Y = D.covV p (P X) (P Y) + q g u p * D.theta p X Y +
      g p (N p) Y * (mvfderiv I (q g u) p (P X) - D.theta p (v p) X) := by
  rw [hessian D hp,sub_add_cancel,← mixed D hp]
  simp only [LocalLevels.Data.lapseHessian,D.hessian_value D.smooth_lapse hp]
  rw [proj_apply g u p Y,map_sub,map_smul,smul_eq_mul,sub_add_cancel]

private theorem product {fr : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,V) p)}
    (he : Observer.OrthoFrame (ι := Fin 3) (g p).toBilinForm fr) (hp : p ∈ U) (i j : Fin 3) :
    |q g u p * D.theta p (fr i) (fr j)| ≤ second D p fr * da g u p := by
  rw [abs_mul,mul_comm]
  exact mul_le_mul (entry (fun z : R2 => D.theta p (fr z.1) (fr z.2)) (i,j))
    (q_le D he hp) (abs_nonneg _) (nonneg _)

theorem d2a_le {fr : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,V) p)}
    (he : Observer.OrthoFrame (ι := Fin 3) (g p).toBilinForm fr) (hp : p ∈ U) :
    d2a D p fr ≤ hess D p fr + 9 * second D p fr * da g u p := by
  let B := fun z : R2 => D.lapseHessian p (P (fr z.1)) (P (fr z.2))
  unfold d2a
  refine (LocalLevels.Data.NormalDerivatives.compare _ B (c := second D p fr * da g u p)
    (fun z => ?_)).trans (add_le_add (double_projection D he hp) ?_)
  · dsimp only [B]
    rw [hessian D hp,show ∀ x y : ℝ, x-y-x = -y by intros; ring,abs_neg]
    exact product D he hp _ _
  · norm_num [R2]
    exact (mul_assoc ..).symm.le

include D in
theorem dq_le {fr : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,V) p)}
    (he : Observer.OrthoFrame (ι := Fin 3) (g p).toBilinForm fr) (hp : p ∈ U) :
    dq g u p fr ≤ 9 * hess D p fr + 9 * second D p fr * da g u p := by
  unfold dq
  refine (from_entries _ (c := 3 * hess D p fr + 3 * second D p fr * da g u p)
    (fun i => ?_)).trans_eq ?_
  · rw [show mvfderiv I (q g u) p (P (fr i)) =
        D.lapseHessian p (P (fr i)) (N p) + D.theta p (v p) (fr i) from
        (sub_eq_iff_eq_add.mp (mixed D hp _).symm)]
    exact (abs_add_le ..).trans (add_le_add (hess_normal_entry D he hp _) (theta_v D he hp _))
  · norm_num
    ring

theorem dv_le {fr : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,V) p)}
    (he : Observer.OrthoFrame (ι := Fin 3) (g p).toBilinForm fr) (hp : p ∈ U) (ha : 3/4 ≤ a p) :
    dv D p fr ≤ 36 * hess D p fr + 324 * second D p fr * da g u p + 24 * da g u p^2 := by
  unfold dv
  refine (from_entries (fun z : R2 => D.covV p (fr z.1) (fr z.2))
    (fun z => covV_entry D he hp (by norm_num : (0:ℝ) < 3/4) ha z.1 z.2)).trans_eq ?_
  norm_num [R2]
  ring

theorem hess_le {fr : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,V) p)}
    (he : Observer.OrthoFrame (ι := Fin 3) (g p).toBilinForm fr) (hp : p ∈ U) :
    hess D p fr ≤ 9 * d2a D p fr + 9 * dq g u p fr + 36 * second D p fr * da g u p := by
  unfold hess
  refine (from_entries (fun z : R2 => D.lapseHessian p (P (fr z.1)) (fr z.2)) (c := d2a D p fr + second D p fr * da g u p +
    (dq g u p fr + 3 * second D p fr * da g u p)) (fun z => ?_)).trans_eq ?_
  · rw [assemble D hp]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_
      (product D he hp _ _))) ?_)
    · exact entry (fun z : R2 => D.covV p (P (fr z.1)) (P (fr z.2))) z
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (n_le D he hp _)).trans ?_
    exact (abs_sub ..).trans (add_le_add (entry (fun i => mvfderiv I (q g u) p (P (fr i))) _)
      (theta_v D he hp _))
  · norm_num [R2]
    ring

end Curvature.Initial.LapseRecovery.Intrinsic
