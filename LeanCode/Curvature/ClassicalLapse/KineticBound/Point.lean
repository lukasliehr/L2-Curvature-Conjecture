import Curvature.ClassicalLapse.KineticBound.Flow
import Curvature.Sequence.InitialHierarchy
import Curvature.DivCurl.Recovery.Sobolev.Pairing

/-!
# Pointwise kinetic variation on the label manifold

The frame at the evaluation time is held fixed for the entire
differentiation. Thus the vanishing quadratic contribution follows
directly from the matrix identity for the shape operator.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic
open Harmonic (X volumeMeasure)
open Tensor (ofFormField metricPair)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (k : BilinearField I M)
    {x : M}

theorem pair_formula (e : DivCurl.Frame hg x) (T : Tensor (TangentSpace I x) 0 2) :
    metricPair (hg.flat x) 0 2 (ofFormField k x) T =
      ∑ i, ∑ j, k x (e.val i) (e.val j) * Tensor.evaluate Fin.elim0 ![e.val i,e.val j] T := by
  letI := tangent_finite I x
  have he (i j) : hg.flat x (e.val i) (e.val j) = if i = j then 1 else 0 := e.property i j
  rw [Tensor.metricPair_ortho he,Bochner.sum_rank_two]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : e.val ∘ ![i,j] = ![e.val i,e.val j] := by funext l; fin_cases l <;> rfl
  rw [Tensor.components_eq_evaluate,Tensor.ofFormField,Tensor.ofBilinear_apply,
    Tensor.components_eq_evaluate,h]
  rfl

theorem ricci_formula (e : DivCurl.Frame hg x) :
    metricPair (hg.flat x) 0 2 (ofFormField k x) (hg.ricciJetTensor 0 x) =
      ∑ i, ∑ j, k x (e.val i) (e.val j) * hg.ricciValue x (e.val i) (e.val j) := by
  letI := tangent_finite I x
  rw [pair_formula hg k e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Tensor.covariant_apply,SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply]
  rfl

theorem ricci_limit (x : M) :
    |metricPair (hg.flat x) 0 2 (ofFormField k x) (hg.ricciJetTensor 0 x)| ≤
      hg.tensorNorm (ofFormField k x) * hg.tensorNorm (hg.ricciJetTensor 0 x) := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have he (i j) : hg.flat x (e.val i) (e.val j) = if i = j then 1 else 0 := e.property i j
  have hK : 0 ≤ hg.tensorNorm (ofFormField k x) := Real.sqrt_nonneg _
  have hR : 0 ≤ hg.tensorNorm (hg.ricciJetTensor 0 x) := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hK hR)
  rw [sq_abs,mul_pow,Bochner.tensorNorm_sq,Bochner.tensorNorm_sq,
    Tensor.metricPair_ortho he,Tensor.metricPair_ortho he,Tensor.metricPair_ortho he]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (Tensor.components e.val 0 2 (ofFormField k x))
    (Tensor.components e.val 0 2 (hg.ricciJetTensor 0 x))

theorem square_formula (hs : ∀ p v w, k p v w = k p w v) (e : DivCurl.Frame hg x)
    (i j : Fin 3) : square g k x (e.val i) (e.val j) =
      (Flow.matrix k e.val * Flow.matrix k e.val) i j := by
  let v := (g x).inverse (k x (e.val j))
  have hv (l : Fin 3) : e.val.repr v l = k x (e.val l) (e.val j) := by
    rw [← e.property.coord]
    change g x ((g x).inverse (k x (e.val j))) (e.val l) = _
    rw [(hg.toSmoothMetric.invertible _).self_apply_inverse,hs]
  change k x (e.val i) v = _
  conv_lhs => rw [← e.val.sum_repr v]
  rw [map_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,smul_eq_mul,hv,mul_comm]
  rfl

namespace Flow

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {b t : ℝ} (F : Flow M b) (ht : t ∈ Ico 0 b)

def ricciTerm (x : M) :=
  F.n t x * metricPair ((F.metric t ht).flat x) 0 2
    (ofFormField (F.k t) x) ((F.metric t ht).ricciJetTensor 0 x)

def hessianTerm (x : M) :=
  metricPair ((F.metric t ht).flat x) 0 2
    (ofFormField (F.k t) x) (Tensor.hessian Initial.basis (F.metric t ht).toSmoothMetric (F.n t) x)

theorem ricci_continuous : Continuous (F.ricciTerm ht) :=
  (F.smooth t ht).continuous.mul
    (Tensor.smooth_metricPair (F.metric t ht).toSmoothMetric (F.regular t ht)
      (Sequence.InitialHierarchy.ricci_regular (F.metric t ht) 0)).continuous

theorem ricci_bound (x : M) :
    |F.ricciTerm ht x| ≤ F.length t x *
      (F.metric t ht).tensorNorm ((F.metric t ht).ricciJetTensor 0 x) := by
  rw [ricciTerm,abs_mul,abs_of_pos (F.range t ht x).1,F.length_eq ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) (F.range t ht x).2).trans
    (ricci_limit _ _ _)

set_option maxHeartbeats 550000 in
theorem derivative (x : M) :
    HasDerivWithinAt (fun s => F.length s x ^ 2)
      (2 * (F.ricciTerm ht x - F.hessianTerm ht x)) (Ico 0 b) t := by
  let H := F.metric t ht
  obtain ⟨e⟩ := DivCurl.frame_nonempty H (by simp [X]) x
  let G := fun r => matrix (F.g r) e.val
  let K := fun r => matrix (F.k r) e.val
  let B : Mat 3 := Matrix.of fun i j => H.ricciValue x (e.val i) (e.val j)
  let A : Mat 3 := Matrix.of fun i j => hessian H (F.n t) x (e.val i) (e.val j)
  have he : G t = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact e.property i j
  have hs : (K t).IsSymm := Matrix.IsSymm.ext fun _ _ => F.symmetric t ht x _ _
  have hg' : HasDerivWithinAt G ((-2*F.n t x) • K t) (Ico 0 b) t :=
    matrix_derivative fun _ _ => F.evolution _ ht x _ _
  have hk : HasDerivWithinAt K (-A + F.n t x • (B - (2:ℝ) • (K t * K t))) (Ico 0 b) t := by
    refine matrix_derivative fun i j => ?_
    have h := F.second t ht x (e.val i) (e.val j)
    rw [square_formula H _ (F.symmetric t ht) e i j] at h
    exact h
  have hh := square_trace_derivative he hs hg' hk
  rw [ricciTerm,hessianTerm,ricci_formula _ _ e,pair_formula _ _ e]
  exact hh.congr_of_mem (fun _ hu => F.length_sq hu e.val) ht

theorem rate_eq (x : M) :
    F.rate t x = 2 * (F.ricciTerm ht x - F.hessianTerm ht x) :=
  (F.derivative ht x).derivWithin (uniqueDiffOn_Ico _ _ _ ht)

include ht in
theorem has_rate (x : M) :
    HasDerivWithinAt (fun s => F.length s x ^ 2) (F.rate t x) (Ico 0 b) t := by
  rw [F.rate_eq ht]
  exact F.derivative ht x

end Flow
end Curvature.ClassicalLapse.Kinetic
