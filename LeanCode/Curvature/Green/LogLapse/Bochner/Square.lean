import Curvature.Green.LogLapse.Bochner.Energy
import Curvature.DivCurl.SpatialBounds

/-!
# Completing the square in the Bochner formula

Part 18, `st:global-maximal:lapse-W2`. Subtract the ordered product
of the differential with itself from the Hessian. The three-dimensional
trace estimate gives positive coefficients for both the full Hessian
and the fourth power of the differential length.
-/

open Filter Module Set Manifold Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Green.LogLapse

open Harmonic (X laplacian)
open DivCurl (Frame tensorBlock blockNorm blockNorm_sq blockNorm_nonneg)
open Tensor

private theorem product_sq (v : Spatial → ℝ) :
    (∑ i, ∑ j, (v i * v j)^2) = (∑ i, v i^2)^2 := by
  simp only [mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [sq]

theorem complete_square (A : Block) (v : Spatial → ℝ) (s W : ℝ)
    (hs : s = ∑ i, v i^2) (ht : ∑ i, A i i = W - s) :
    (blockNorm A ^ 2 + s^2) / 36 ≤
      blockNorm A ^ 2 - 2 * (∑ i, ∑ j, A i j * (v i * v j)) + 4 * W^2 := by
  let B : Block := Matrix.of fun i j => A i j - v i * v j
  have hb : B.trace = W - 2*s := by
    simp only [DivCurl.trace_apply,B,Matrix.of_apply,Finset.sum_sub_distrib,ht,← sq,← hs]
    ring
  have htrace := pow_le_pow_left₀ (abs_nonneg _) (DivCurl.block_trace_bound B) 2
  rw [sq_abs,hb,mul_pow,Real.sq_sqrt (by norm_num)] at htrace
  have hend : blockNorm B ^ 2 =
      blockNorm A ^ 2 + s^2 - 2 * ∑ i, ∑ j, A i j * (v i * v j) := by
    rw [blockNorm_sq,blockNorm_sq,hs,← product_sq]
    simp only [B,Matrix.of_apply,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      mul_assoc,← Finset.mul_sum]
    ring
  have hupper : blockNorm A ^ 2 ≤ 2 * blockNorm B ^ 2 + 2 * s^2 := by
    rw [blockNorm_sq,blockNorm_sq,hs,← product_sq]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [show B i j = A i j - v i * v j from rfl]
    nlinarith only [sq_nonneg (A i j - 2 * (v i * v j))]
  linarith only [htrace,hend,hupper,sq_nonneg (s-7*W),sq_nonneg W,sq_nonneg (blockNorm B)]

private theorem block_pair_le (A : Block) (v : Spatial → ℝ) :
    |∑ i, ∑ j, A i j * (v i * v j)| ≤ blockNorm A * ∑ i, v i ^ 2 := by
  apply le_of_sq_le_sq _ (mul_nonneg (blockNorm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [sq_abs,mul_pow,blockNorm_sq,← product_sq]
  simpa only [Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t : Spatial × Spatial => A t.1 t.2)
      (fun t => v t.1 * v t.2)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {x : M}
    {w : M → ℝ} {k : Field X M 0 2}

theorem frame_energy (e : Frame hg x) (w : M → ℝ) :
    f hg w x = ∑ i, mvfderiv I w x (e.val i) ^ 2 := by
  rw [f_eq hg,z,DivCurl.differentialNorm_sq hg w e]
  rfl

theorem hessian_lower (hw : ContMDiff I ℝ₀ ∞ w) (x : M)
    (he : laplacian hg w x = V hg k x - f hg w x) :
    (P hg w x ^ 2 + f hg w x ^ 2) / 36 ≤ P hg w x ^ 2 -
      mvfderiv I (f hg w) x (gradient I g w x) + 4 * V hg k x ^ 2 := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have hn := DivCurl.tensorNorm_block (L := hg.flat x) (b := e.val) (fun i j => e.property i j)
    (hessian b₀ hg.toSmoothMetric w x)
  rw [P,show hg.tensorNorm (hessian b₀ hg.toSmoothMetric w x) = _ from hn, energy_cross hg hw e]
  exact complete_square _ _ _ _ (frame_energy hg e w) ((frame_hessian hg hw e).symm.trans he)

private theorem bilinear_sum {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (e : Basis Spatial ℝ Y) (A : LinearMap.BilinForm ℝ Y) (v : Y) :
    A v v = ∑ i, ∑ j, A (e i) (e j) * (e.repr v i * e.repr v j) := by
  conv_lhs => rw [← e.sum_repr v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ricci_bound (w : M → ℝ) (x : M) :
    |hg.ricciValue x (gradient I g w x) (gradient I g w x)| ≤ R hg x * f hg w x := by
  letI := tangent_finite I x
  letI : RiemannianBundle (fun p : M => TangentSpace I p) := hg.tangentMetric
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  let A := tensorBlock e.val (hg.ricciJetTensor 0 x)
  let L := ((Chart.ricci (hg.representative x) (extChartAt I x x)).bilinearComp
    (chartD I x x) (chartD I x x)).toBilinForm
  have hA (i j) : L (e.val i) (e.val j) = A i j := by
    rw [show A i j = components e.val 0 2 (hg.ricciJetTensor 0 x) (Fin.elim0,![i,j]) from rfl,
      components_eq_evaluate,← covariant_apply,SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply]
    have he : e.val ∘ ![i,j] = ![e.val i,e.val j] := by
      funext a
      fin_cases a <;> rfl
    rw [he]
    rfl
  have hnorm : R hg x = blockNorm A :=
    DivCurl.tensorNorm_block (L := hg.flat x) (b := e.val) (fun i j => e.property i j) _
  change |L (gradient I g w x) (gradient I g w x)| ≤ _
  rw [bilinear_sum e.val,hnorm,frame_energy hg e]
  simp only [gradient_coord hg,hA]
  exact block_pair_le _ _

end Curvature.Green.LogLapse
