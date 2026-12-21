import Curvature.DivCurl.Recovery.TensorCutoff
import Curvature.Sequence.InitialHierarchy
import Curvature.Calculus.ScalarBound
import Curvature.Tensor.WeightedContractions

/-!
# Single factors in the initial products

For Lemma 126.3 (`st:initial-all:products`) derive the spatial
supremum estimate by applying the scalar regularization of the
covariant length twice. The second form has no global L² hypothesis.
Its fourth norm follows from the trace of the Ricci tensor.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Terminal.InitialProducts

open Harmonic (X)
open Tensor.WeightedContractions (Factor)
open Sequence (ControlledCover)
open Sequence.InitialHierarchy (ricci_regular form_regular)
local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

universe u v
variable (D : MaximalData.{u})

/-- The factor 1 accounts for the identity matrix in an orthonormal
frame. The product lemma itself only needs the other three cases. -/
def magnitude (a : Factor) (x : D.M) : ℝ :=
  if a = .g then 1 else D.metric.tensorNorm (a.value D.metric D.k_regular.coarea x)

def prod (l : List Factor) (x : D.M) := (l.map fun a => magnitude D a x).prod

def weight (l : List Factor) := (l.map Factor.weight).sum

theorem magnitude_nonneg (a : Factor) (x : D.M) : 0 ≤ magnitude D a x := by
  unfold magnitude
  split
  · exact zero_le_one
  · exact Real.sqrt_nonneg _

theorem continuous_magnitude (a : Factor) : Continuous (magnitude D a) := by
  unfold magnitude
  by_cases ha : a = .g
  · simp [ha,continuous_const]
  · simp only [if_neg ha]
    exact a.continuous_length D.metric D.k_regular.coarea

theorem continuous_prod (l : List Factor) : Continuous (prod D l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (continuous_magnitude D a).mul ih

theorem prod_nonneg (l : List Factor) (x : D.M) : 0 ≤ prod D l x := by
  induction l with
  | nil => exact zero_le_one
  | cons a l ih => exact mul_nonneg (magnitude_nonneg D a x) ih

local notation "μ" => D.metric.spatialVolume b₀

theorem pair_k :
    eLpNorm (fun x => magnitude D .k x * magnitude D .k x) 2 μ ≤ ENNReal.ofReal (√3) * D.P 0 := by
  have he := (D.metric.scalar_bound (k := D.k) (fun p => (D.constraints p).2.2)).1
  rw [IsRiemannian.scalarLp_univ] at he
  simp_rw [← sq]
  exact he.trans_le D.scalar_bound

variable {j m : ℕ}

theorem R_le (h : j ≤ m) :
    D.metric.tensorLp b₀ 2 univ (D.metric.ricciJetTensor j) ≤ D.P m := by
  rw [D.metric.tensorLp_two_eq_tensorL2 (D.metric.regular_ricciJetTensor
    (chartExtensions_of_smooth contMDiff_id) Initial.basis j)]
  exact (D.metric.intrinsic_le D.k_regular.coarea h).1

theorem J_le (h : j ≤ m) :
    D.metric.tensorLp b₀ 2 univ (D.metric.covJets D.k_regular.coarea (j+1)) ≤ D.P m := by
  rw [D.metric.tensorLp_two_eq_tensorL2 (D.metric.covJets_regular D.k_regular.coarea (j+1))]
  exact (D.metric.intrinsic_le D.k_regular.coarea h).2

theorem magnitude_two (a : Factor) (ha : 2 ≤ a.weight) :
    eLpNorm (magnitude D a) 2 μ ≤ D.P (a.weight-2) := by
  cases a with
  | g | k => simp [Factor.weight] at ha
  | R j =>
    have h := R_le D (le_refl j)
    rw [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ] at h
    simpa only [Factor.weight,Nat.add_sub_cancel] using! h
  | J j =>
    have h := J_le D (le_refl j)
    rw [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ] at h
    simpa only [Factor.weight,Nat.add_sub_cancel] using! h

variable (r S N B : ℝ)

def sixth := S * √N * (1 + r⁻¹)

def secondSixth :=
  S * √N * (√3 * B + r ^ (-(1/4:ℝ)) * (1 + √3 * B))

def pointConstant :=
  1 + S * (r^(-(1/2:ℝ)) + r^((1/2:ℝ))) * (sixth r S N + secondSixth r S N B)

variable {r S N B} {κ : Type v} {p : κ → D.M}
    (h : ControlledCover.{u,0,0,v} D.metric r S N p)
    (hB : 0 ≤ B) (h₀ : D.P 0 ≤ ENNReal.ofReal B)

include h

theorem sixth_nonneg : 0 ≤ sixth r S N := by
  have hs := zero_le_one.trans h.sobolev
  have hr := h.scale.1
  unfold sixth
  positivity

theorem six {d : ℕ} {Z : Tensor.Field X D.M 0 d}
    (hs : Tensor.RegularOn Initial.basis ∞ Z univ)
    (hz : D.metric.tensorLp b₀ 2 univ Z ≤ D.P m)
    (hd : D.metric.tensorLp b₀ 2 univ
      (Tensor.covariantDerivative Initial.basis D.metric.toSmoothMetric Z) ≤ D.P m) :
    D.metric.tensorLp b₀ 6 univ Z ≤ ENNReal.ofReal (sixth r S N) * D.P m := by
  have hr := h.scale.1
  have hS := zero_le_one.trans h.sobolev
  refine (h.tensor_six hs).1.trans ((mul_le_mul_right (add_le_add hd (mul_le_mul_right hz _)) _).trans_eq ?_)
  rw [sixth,ENNReal.ofReal_mul (by positivity : 0 ≤ S*√N),ENNReal.ofReal_mul hS,
    ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
    mul_assoc _ (1 + ENNReal.ofReal r⁻¹),add_mul,one_mul]

theorem R_six (hj : j+1 ≤ m) :
    D.metric.tensorLp b₀ 6 univ (D.metric.ricciJetTensor j) ≤
      ENNReal.ofReal (sixth r S N) * D.P m := by
  apply six D h (ricci_regular D.metric j) (R_le D (by omega))
  rw [← D.metric.ricciJetTensor_succ Initial.basis]
  exact R_le D hj

theorem J_six (hj : j+1 ≤ m) :
    D.metric.tensorLp b₀ 6 univ (D.metric.covJets D.k_regular.coarea (j+1)) ≤
      ENNReal.ofReal (sixth r S N) * D.P m := by
  apply six D h (form_regular D.metric D.k_regular _) (J_le D (by omega))
  rw [← D.metric.covJets_succ D.k_regular.coarea]
  exact J_le D hj

include hB

theorem secondSixth_nonneg : 0 ≤ secondSixth r S N B := by
  have hs := zero_le_one.trans h.sobolev
  have hr := h.scale.1
  unfold secondSixth
  positivity

theorem point_ge : 1 ≤ pointConstant r S N B := by
  have hs := zero_le_one.trans h.sobolev
  have hr := h.scale.1
  have ha := sixth_nonneg D h
  have hb := secondSixth_nonneg D h hB
  exact le_add_of_nonneg_right (by positivity)

include h₀ in
theorem k_six :
    D.metric.tensorLp b₀ 6 univ (Tensor.ofFormField D.k) ≤ ENNReal.ofReal (secondSixth r S N B) := by
  apply DivCurl.Recovery.initial_six h D.k_regular (show 0 ≤ √3 * B by positivity)
  · have hs : 1 ≤ √(3:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have ha := J_le D (le_refl 0)
    rw [D.metric.covJets_succ D.k_regular.coarea 0,D.metric.covJets_zero] at ha
    exact ha.trans (h₀.trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hB hs)))
  · rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ √3)]
    exact D.scalar_bound.trans (mul_le_mul_right h₀ _)

end Curvature.Terminal.InitialProducts
