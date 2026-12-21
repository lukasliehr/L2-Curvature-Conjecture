import Curvature.DivCurl.Recovery.Sobolev.Pairing
import Curvature.DivCurl.Notation.Geometry
import Curvature.Introduction.Size.Norm

/-!
# Regularized Kato estimate on the spatial manifold

For `st:a21-intrinsic-recovery:bounds`, subtract the regularization
parameter after taking the square root. This gives a nonnegative function
bounded by the original length, also on an infinite-volume manifold.
The derivative estimate has constant one and includes tensors of rank zero.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.DivCurl.Recovery.Kato
open Harmonic (X)
open Tensor

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

def regularize {Y : Type*} (f : Y → ℝ) (t : ℝ) (x : Y) :=
  Real.sqrt (f x ^ 2 + t ^ 2) - t

theorem range {Y : Type*} {f : Y → ℝ} {t : ℝ} (ht : 0 < t) {x : Y} (hf : 0 ≤ f x) :
    regularize f t x ∈ Icc 0 (f x) := by
  refine ⟨sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))),
    sub_le_iff_le_add.mpr (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)⟩
  nlinarith [mul_nonneg hf ht.le]

theorem limit {Y : Type*} {f : Y → ℝ} {x : Y} (hf : 0 ≤ f x) :
    Tendsto (fun n : ℕ => regularize f (1 / (n+1:ℝ)) x) atTop (𝓝 (f x)) := by
  have hc : Continuous (fun t => regularize f t x) := by unfold regularize; fun_prop
  simpa only [Function.comp_def, regularize, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.sqrt_sq hf, sub_zero]
    using hc.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ X}
    {d : ℕ} {F : Field X M 0 d} {t : ℝ}

private theorem smooth_square (hF : RegularOn b ∞ F univ) :
    ContMDiff I R ∞ (fun x => hg.tensorNorm (F x) ^ 2) := by
  simp only [Bochner.tensorNorm_sq]
  exact smooth_metricPair hg.toSmoothMetric hF hF

theorem regular (hF : RegularOn b ∞ F univ) (ht : 0 < t) :
    ContMDiff I R 1 (regularize (fun x => hg.tensorNorm (F x)) t) := by
  have h := (smooth_square hg hF).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  intro x
  have hc := (h x).add (contMDiffAt_const (c := t^2))
  have hs : ContMDiffAt I R 1 (fun q => Real.sqrt (hg.tensorNorm (F q) ^ 2 + t^2)) x :=
    ContDiffAt.comp_contMDiffAt (f := fun q => hg.tensorNorm (F q) ^ 2 + t^2)
      (Real.contDiffAt_sqrt (by positivity)) hc
  exact hs.sub (contMDiffAt_const (c := t))

omit [IsManifold I ∞ M] in
private theorem regularize_deriv {f : M → ℝ} (hf : ContMDiff I R ∞ (fun x => f x ^ 2))
    (ht : 0 < t) (x : M) (v : TangentSpace I x) :
    mvfderiv I (regularize f t) x v =
      (1 / (2 * Real.sqrt (f x ^ 2 + t ^ 2))) * mvfderiv I (fun q => f q ^ 2) x v := by
  let u := fun y => f y ^ 2
  let φ := fun z : ℝ => Real.sqrt (z + t ^ 2) - t
  have hd : HasDerivAt φ (1 / (2 * Real.sqrt (u x + t ^ 2))) (u x) := by
    have hh := ((hasDerivAt_id' (u x)).add_const (t ^ 2)).sqrt
      (show u x + t ^ 2 ≠ 0 by unfold u; positivity)
    simpa only [one_mul,mul_one] using hh.sub_const t
  have he := mfderiv_comp x hd.differentiableAt.mdifferentiableAt (hf.mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv] at he
  refine (DFunLike.congr_fun he v).trans ?_
  change fderiv ℝ φ (u x) (mvfderiv I u x v) =
    (1 / (2 * Real.sqrt (u x + t ^ 2))) * mvfderiv I u x v
  rw [fderiv_eq_deriv_mul,hd.deriv]

private theorem direction (hF : RegularOn b ∞ F univ) (ht : 0 < t)
    {x : M} (B : Frame hg x) (v : TangentSpace I x) :
    mvfderiv I (regularize (fun q => hg.tensorNorm (F q)) t) x v ^ 2 ≤
      hg.tensorNorm (covAt b hg.toSmoothMetric F x v) ^ 2 := by
  let A := covAt b hg.toSmoothMetric F x v
  let w := Real.sqrt (hg.tensorNorm (F x) ^ 2 + t ^ 2)
  have hw : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have he (i j) : hg.flat x (B.val i) (B.val j) = if i = j then 1 else 0 := B.property i j
  have hp : metricPair (hg.flat x) 0 d (F x) A = metricPair (hg.flat x) 0 d A (F x) := by
    rw [metricPair_ortho he,metricPair_ortho he]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcs : metricPair (hg.flat x) 0 d A (F x) ^ 2 ≤
      hg.tensorNorm A ^ 2 * hg.tensorNorm (F x) ^ 2 := by
    rw [Bochner.tensorNorm_sq,Bochner.tensorNorm_sq,metricPair_ortho he,
      metricPair_ortho he,metricPair_ortho he]
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (components B.val 0 d A) (components B.val 0 d (F x))
  have hq : mvfderiv I (fun y => hg.tensorNorm (F y) ^ 2) x v =
      2 * metricPair (hg.flat x) 0 d A (F x) := by
    simp only [Bochner.tensorNorm_sq]
    rw [mvfderiv_metricPair hg.toSmoothMetric hF hF,hp,two_mul]
  rw [regularize_deriv (smooth_square hg hF) ht,hq,show
    (1 / (2 * w)) * (2 * metricPair (hg.flat x) 0 d A (F x)) =
      metricPair (hg.flat x) 0 d A (F x) / w by field_simp,div_pow,div_le_iff₀ (by positivity)]
  exact hcs.trans (mul_le_mul_of_nonneg_left (by
    unfold w
    rw [Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))

/-- The newest derivative slot is the one summed over the spatial frame. -/
theorem derivative (hF : RegularOn b ∞ F univ) (ht : 0 < t) (x : M) :
    hg.differentialNorm (regularize (fun q => hg.tensorNorm (F q)) t) x ≤
      hg.tensorNorm (covariantDerivative b hg.toSmoothMetric F x) := by
  obtain ⟨B⟩ := frame_nonempty hg (by simp [X]) x
  apply le_of_sq_le_sq _ (show 0 ≤ hg.tensorNorm (covariantDerivative b hg.toSmoothMetric F x)
    from Real.sqrt_nonneg _)
  rw [differentialNorm_sq hg _ B,hg.covariant_square_ortho B.val B.property,sum_tuples_succ]
  refine Finset.sum_le_sum fun i _ => (direction hg hF ht B (B.val i)).trans_eq ?_
  rw [← covariantDerivative_insert,hg.covariant_square_ortho B.val B.property]
  simp only [insert_basis]

end Curvature.DivCurl.Recovery.Kato
