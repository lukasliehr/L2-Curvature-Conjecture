import Curvature.Registration.Family.Fields.Bounds
import Curvature.Registration.Family.Cylinder

/-!
# The fourth-power derivative of the full connection

For `jet:trace`, differentiate the square of the coordinate square
sum. This formula applies even at a zero of the full connection.
In the fixed normal product the time derivative is the lapse times
the observer derivative in every scalar entry.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Model)
open SpatialCap (times)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
namespace JetTrace

variable {ι : Type*} [Fintype ι]

def magnitude (f : ι → ℝ) := √(∑ i, f i ^ 2)
theorem magnitude_sq (f : ι → ℝ) : magnitude f ^ 2 = ∑ i, f i ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem derivative_fourth {f : ℝ → ι → ℝ} {w : ι → ℝ} {n t : ℝ}
    (hn : n ∈ Icc 0 1) (hd : ∀ i, HasDerivAt (fun s => f s i) (n*w i) t) :
    ∃ d : ℝ, HasDerivAt (fun s => magnitude (f s)^4) d t ∧
      |d| ≤ 4*magnitude (f t)^3*magnitude w := by
  let Q (s : ℝ) := ∑ i, f s i ^ 2
  let P := ∑ i, f t i * w i
  have he : HasDerivAt Q (2*n*P) t := by
    have H (i) : HasDerivAt (fun s => f s i ^ 2) (2*n*(f t i * w i)) t := by
      convert! (hd i).pow 2 using 1
      norm_num
      ring
    rw [show 2*n*P = ∑ i, 2*n*(f t i*w i) from Finset.mul_sum _ _ _]
    exact HasDerivAt.fun_sum fun i _ => H i
  have hh : (fun s => magnitude (f s)^4) = fun s => Q s ^ 2 := by
    funext s
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,magnitude_sq]
  have hm (v : ι → ℝ) : 0 ≤ magnitude v := Real.sqrt_nonneg _
  have hp : |P| ≤ magnitude (f t) * magnitude w := by
    apply le_of_sq_le_sq _ (mul_nonneg (hm _) (hm _))
    rw [sq_abs,mul_pow,magnitude_sq,magnitude_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hh]
  refine ⟨_,he.pow 2,?_⟩
  have hQ : Q t = magnitude (f t)^2 := (magnitude_sq _).symm
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  simp only [hQ,abs_mul,abs_of_nonneg hn.1,abs_of_nonneg (sq_nonneg (magnitude (f t))),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2*magnitude (f t)^2 * (2*1*(magnitude (f t)*magnitude w)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left hn.2 (by norm_num : (0:ℝ) ≤ 2)) hp (abs_nonneg _)
        (by norm_num)) (by positivity)
    _ = _ := by ring

end JetTrace

namespace UnitSlab
variable (R : UnitSlab true) {t : ℝ} {x : X}

theorem label_derivative {u : R.M → ℝ} (hu : SmoothScalar L u) (ht : t ∈ Ioo (-1:ℝ) 0) :
    HasDerivAt (fun s => u (R.Y (s,x)))
      (R.n (R.Y (t,x)) * R.C.T u (R.Y (t,x))) t := by
  have hn : SpatialCap.slab ∈ 𝓝 (t,x) := prod_mem_nhds
    (Icc_mem_nhds ht.1 ht.2) univ_mem
  have hY := (R.Y_smooth.contMDiffAt hn).mdifferentiableAt (by simp)
  have he := R.frame_eq_mfderivWithin_Y (z := (t,x)) (mem_of_mem_nhds hn)
  rw [mfderivWithin_of_mem_nhds hn] at he
  have hD := mfderiv_comp (t,x) (hu.mdifferentiable _) hY
  rw [mfderiv_eq_fderiv,← he] at hD
  have h := (mdifferentiableAt_iff_differentiableAt.mp
    ((hu.mdifferentiable _).comp (t,x) hY)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hv := DFunLike.congr_fun hD ((1,0) : Model)
  change fderiv ℝ (u ∘ R.Y) (t,x) (1,0) =
    mvfderiv L u (R.Y (t,x)) (R.frame t x (1,0)) at hv
  rw [frame,Scalar.frame_time,normalVelocity,map_smul,smul_eq_mul] at hv
  rw [hv] at h
  change HasDerivAt _ (_ * mvfderiv L u (R.Y (t,x)) (R.C.e 0 (R.Y (t,x)))) _
  rw [R.C.e_zero]
  exact h

theorem derivative_length (ht : t ∈ Ioo (-1:ℝ) 0) (x : X) :
    ∃ d : ℝ, HasDerivAt (fun s => R.arrayLength R.C.A (R.Y (s,x))^4) d t ∧
      |d| ≤ 4 * R.arrayLength R.C.A (R.Y (t,x)) ^ 3 *
        R.arrayLength (R.dt R.C.A) (R.Y (t,x)) := by
  let q (s : ℝ) (i : Fin 4 × Fin 4 × Fin 4) := R.C.A i.1 (R.Y (s,x)) i.2.1 i.2.2
  let w (i : Fin 4 × Fin 4 × Fin 4) := R.dt R.C.A i.1 (R.Y (t,x)) i.2.1 i.2.2
  have hd (i) : HasDerivAt (fun s => q s i) (R.n (R.Y (t,x)) * w i) t :=
    R.label_derivative (R.C.smooth_A i.1 i.2.1 i.2.2) ht
  have hh := JetTrace.derivative_fourth (f := q)
    (show R.n (R.Y (t,x)) ∈ Icc 0 1 from ⟨(R.slab.slab.lapse_pos _).le,R.cartan.lapse_le _⟩) hd
  simpa only [JetTrace.magnitude,Fintype.sum_prod_type,q,w,arrayLength] using hh

theorem derivative_split (p : R.M) :
    R.arrayLength (R.dt R.C.A) p ≤
      R.arrayLength (R.dt R.C.spatialA) p + R.arrayLength (R.dt R.A₀) p := by
  let U := R.arrayLength (R.dt R.C.spatialA) p
  let V := R.arrayLength (R.dt R.A₀) p
  have hu : 0 ≤ U := Real.sqrt_nonneg _
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (add_nonneg hu hv)
  have he : R.arrayLength (R.dt R.C.A) p ^ 2 = V^2 + U^2 := by
    unfold U V arrayLength
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      Fin.sum_univ_succ,Fintype.sum_unique (ι := Unit)]
    rfl
  rw [he]
  nlinarith only [mul_nonneg hu hv]

theorem continuous_length {ι : Type*} [Fintype ι] (U : ι → R.M → Connection.Mat)
    (hu : ∀ i j k, Continuous (fun p => U i p j k)) :
    Continuous (R.arrayLength U) := by
  apply Continuous.sqrt
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => (hu i j k).pow _

theorem continuous_time_length {ι : Type*} [Fintype ι] (U : ι → R.M → Connection.Mat)
    (hu : ∀ i j k, SmoothScalar L (fun p => U i p j k)) :
    Continuous (R.arrayLength (R.dt U)) :=
  R.continuous_length _ fun i j k =>
    ((hu i j k).directional (R.C.smooth 0)).mdifferentiable.continuous

end UnitSlab
end Curvature.Registration
