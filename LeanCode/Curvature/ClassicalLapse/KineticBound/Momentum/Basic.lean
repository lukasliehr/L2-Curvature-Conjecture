import Curvature.Sequence.InitialHierarchy.Current
import Curvature.DivCurl.CompactParts
import Curvature.Geometry.Bochner.Norm

/-!
# Momentum current of a symmetric two-tensor

For `st:fd207-2:kinetic-bound`, contract the differential of n
with k, leaving the first index of k free. The initial hierarchy
pairing has exactly this slot order, and all its contractions
commute with the metric connection.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic
open Harmonic (X volumeMeasure)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty sum_tuples_succ)
open Sequence.InitialHierarchy (combine combine_components combine_add regular_combine
  covAlong_combine covAlong_permute)
open Bochner (dfTensor)

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} (hg : IsRiemannian I g) {n η : M → ℝ} {p : M}

local instance tangent (p : M) : FiniteDimensional ℝ (TangentSpace I p) :=
  tangent_finite I p

local notation "dn" => dfTensor b₀ hg.toSmoothMetric n
local notation "dK" => covariantDerivative b₀ hg.toSmoothMetric (ofFormField k)
local notation "Hₙ" => hessian b₀ hg.toSmoothMetric n


namespace Momentum

def vectorTensor (k : BilinearField I M) (n : M → ℝ) : Field X M 1 0 :=
  fun p => combine (d := 1) (hg.flat p)
    (product (dfTensor b₀ hg.toSmoothMetric n p) (ofFormField k p))

def vector (k : BilinearField I M) (n : M → ℝ) : TangentField X M :=
  vectorFieldEquiv X M (vectorTensor hg k n)

theorem df_regular (hn : ContMDiff I R ∞ n) : RegularOn b₀ ∞ dn univ :=
  smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
    (smooth_scalar b₀ isOpen_univ hn.contMDiffOn)

theorem regular (hk : RegularOn b₀ ∞ (ofFormField k) univ) (hn : ContMDiff I R ∞ n) :
    RegularOn b₀ ∞ (vectorTensor hg k n) univ :=
  regular_combine hg ((df_regular hg hn).product hk)

theorem smooth (hk : RegularOn b₀ ∞ (ofFormField k) univ) (hn : ContMDiff I R ∞ n) :
    SmoothOn (vector hg k n) univ :=
  smooth_vectorFieldEquiv b₀ isOpen_univ (regular hg hk hn)

theorem component (k : BilinearField I M) (n : M → ℝ) (e : Frame hg p) (i : Spatial) :
    e.val.repr (vector hg k n p) i =
      ∑ J, components e.val 0 1 (dfTensor b₀ hg.toSmoothMetric n p) (Fin.elim0,J) *
        components e.val 0 2 (ofFormField k p) (Fin.elim0,Fin.cons i J) :=
  (DivCurl.vector_component e.val (vectorTensor hg k n p) i).trans
    (combine_components (hg.flat p) (hg.symm p) e.val (fun a l => e.property a l) _ _ i)

theorem length (k : BilinearField I M) (hn : ContMDiff I R ∞ n) (p : M) :
    √(g p (vector hg k n p) (vector hg k n p)) ≤
      hg.tensorNorm (ofFormField k p) * hg.differentialNorm n p := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  let V := vector hg k n p
  have he : hg.differentialNorm n p ^ 2 = hg.tensorNorm (dn p) ^ 2 := by
    rw [Bochner.df_norm hg hn,DivCurl.differentialNorm_sq hg n e]
    rw [show g p (gradient I g n p) (gradient I g n p) =
      (g p).toBilinForm (gradient I g n p) (gradient I g n p) from rfl,e.property.squared]
    refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
    rw [← e.property.coord]
    exact (hg.gradient_pairing n p (e.val i)).symm
  change √((g p).toBilinForm V V) ≤ _
  rw [e.property.squared,mul_comm (hg.tensorNorm _)]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (hg.differentialNorm_nonneg _ _) (Real.sqrt_nonneg _),?_⟩
  rw [mul_pow,he,hg.covariant_square_ortho e.val e.property,
    hg.covariant_square_ortho e.val e.property,sum_tuples_succ (n := 1),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold V
  rw [component]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

theorem derivative (hk : RegularOn b₀ ∞ (ofFormField k) univ) (hn : ContMDiff I R ∞ n)
    (v : TangentSpace I p) :
    covAt b₀ hg.toSmoothMetric (vectorTensor hg k n) p v =
      combine (d := 1) (hg.flat p) (product (Tensor.insert 0 v (Hₙ p)) (ofFormField k p)) +
      combine (d := 1) (hg.flat p) (product (dn p) (Tensor.insert 0 v (dK p))) := by
  classical
  let Y : TangentField X M := Function.update (0 : TangentField X M) p v
  have hh := df_regular hg hn
  have h := covAlong_combine hg Y (d := 1) (p := p) (hh.product hk)
  rw [covAlong_product hg.toSmoothMetric Y isOpen_univ (mem_univ p) hh hk,combine_add] at h
  simp only [covAlong,show Y p = v from Function.update_self ..] at h
  rw [hessian,covariantDerivative_insert,covariantDerivative_insert]
  exact h

end Momentum
end Curvature.ClassicalLapse.Kinetic
