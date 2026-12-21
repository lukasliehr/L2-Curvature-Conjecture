import Curvature.Hilbert.NFLapse.Potential

/-!
# Pointwise commuted lapse equation

The scalar product term with no derivatives on the lapse is
kept separate. All the remaining factors of the lapse then
carry strictly positive order.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X volumeMeasure)
open Hilbert
open Tensor (Field RegularOn covariantDerivative)
local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace Family
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {a b base : ℝ} (F : Family A a b base)
    (t : ℝ) (ht : t ∈ Icc a b)
local notation "μ" => volumeMeasure (F.metric t ht)

open Commuted (jet)
set_option maxHeartbeats 650000

def nLength (i : ℕ) (x : M) := (F.metric t ht).tensorNorm (jet (F.metric t ht) (F.n t) i x)

theorem n_zero (x : M) : F.nLength t ht 0 x = F.n t x := by
  apply (sq_eq_sq₀ (show 0 ≤ F.nLength t ht 0 x from Real.sqrt_nonneg _)
    (F.n_range t ht x).1.le).mp
  rw [nLength,(F.metric t ht).scalar_square,jet,Tensor.scalar,LinearEquiv.apply_symm_apply]

theorem lapse_product (m : ℕ) (x : M) :
    (F.metric t ht).tensorNorm
      (jet (F.metric t ht) (Harmonic.laplacian (F.metric t ht) (F.n t)) m x) ≤
      F.VLength t ht m x + ∑ i : Fin m, (m.choose (i.val+1) : ℝ) *
        (F.nLength t ht (i.val+1) x * F.VLength t ht (m-(i.val+1)) x) := by
  have hn := F.n_smooth t ht
  have hv := F.V_smooth t ht
  have he : Harmonic.laplacian (F.metric t ht) (F.n t) =
      fun p => F.n t p * F.V t ht p := funext (F.lapse t ht)
  have he' := CovariantProducts.scalar_bound (F.metric t ht)
    (Tensor.smooth_scalar Initial.basis isOpen_univ hn.contMDiffOn)
    (Tensor.smooth_scalar Initial.basis isOpen_univ hv.contMDiffOn)
    (Tensor.smooth_scalar Initial.basis isOpen_univ (hn.mul hv).contMDiffOn) m x
  simp_rw [CovariantProducts.length,Commuted.norm_covJets_scalar (F.metric t ht) (hn.mul hv),
    Commuted.norm_covJets_scalar (F.metric t ht) hn,
    Commuted.norm_covJets_scalar (F.metric t ht) hv] at he'
  rw [he]
  refine he'.trans ?_
  rw [Finset.sum_range_succ',add_comm,← Fin.sum_univ_eq_sum_range,Nat.choose_zero_right,
    Nat.cast_one,one_mul,Nat.sub_zero]
  refine add_le_add ?_ le_rfl
  change F.nLength t ht 0 x * F.VLength t ht m x ≤ _
  rw [F.n_zero]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (F.n_range t ht x).2

variable {m j : ℕ}

theorem lapse_rough (hm : m < j) (x : M) :
    (F.metric t ht).tensorNorm (rough (F.metric t ht)
      (jet (F.metric t ht) (F.n t) m) x) ≤
      F.VLength t ht m x +
        (∑ i : Fin m, (m.choose (i.val+1) : ℝ) *
          ((2:ℝ)^(m-(i.val+1)) * point F.S (F.Q j)^2 * F.nLength t ht (i.val+1) x)) +
        Commuted.constant m * ∑ i : Fin m, 9 * point F.S (F.Q j) *
          F.nLength t ht ((Fin.rev i).val+1) x := by
  let R := rough (F.metric t ht) (jet (F.metric t ht) (F.n t) m) x
  let L := jet (F.metric t ht) (Harmonic.laplacian (F.metric t ht) (F.n t)) m x
  have ha := Commuted.norm_add (F.metric t ht) L (R-L)
  rw [show L+(R-L) = R by rw [add_comm,sub_add_cancel]] at ha
  refine ha.trans (add_le_add ((F.lapse_product t ht m x).trans
    (add_le_add le_rfl (Finset.sum_le_sum ?_))) ((Commuted.commuted_bound (F.metric t ht)
      (F.n_smooth t ht) m x).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_)
        (Commuted.constant_nonneg m))))
  · intro i _
    rw [mul_comm (F.nLength t ht (i.val+1) x)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (F.V_point t ht (by omega : m-(i.val+1) < j) x) (Real.sqrt_nonneg _)) (by positivity)
  · intro i _
    rw [show (Fin.rev i).val+1 = m-i.val from by
      change m - (i.val+1) + 1 = _
      omega]
    refine mul_le_mul_of_nonneg_right ((F.curvature_point t ht i.val x).trans ?_)
      (Real.sqrt_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F.Q_mono (by omega : i.val+2 ≤ j))
      F.pointCost_nonneg) (by norm_num)

end Family
end Curvature.ClassicalLapse
