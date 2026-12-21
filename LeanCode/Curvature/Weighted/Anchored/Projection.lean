import Curvature.Weighted.Anchored.Source

/-!
# The bounded solution operator for D div

Apply a single scalar central-weight inverse to each component, then
reassemble the column in the weighted Hilbert space. This operator
acts on arbitrary equivalence classes in A.

See `st:fd204-1:anchored-correction`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted.Anchored

def assemble (v : Fin 3 → Scalar) (x : X) : X :=
  WithLp.toLp 2 fun i => Hs.repr (v i) x

theorem assemble_mem (v : Fin 3 → Scalar) : MemA (assemble v) :=
  vec_mem.mpr fun i => Hs.mem (v i)

def buildColumn : (Fin 3 → Scalar) →ₗ[ℝ] Column where
  toFun v := (assemble_mem v).toHs ℝ
  map_add' v w := by
    apply Hs.ext
    refine ((assemble_mem (v+w)).repr_toHs ℝ).trans ?_
    refine EventuallyEq.trans ?_ (Hs.repr_add _ _).symm
    filter_upwards [(assemble_mem v).repr_toHs ℝ,(assemble_mem w).repr_toHs ℝ,
      ae_all_iff.mpr fun i => Hs.repr_add (v i) (w i)] with x hv hw he
    rw [Pi.add_apply,hv,hw]
    exact PiLp.ext fun i => he i
  map_smul' c v := by
    apply Hs.ext
    refine ((assemble_mem (c • v)).repr_toHs ℝ).trans ?_
    refine EventuallyEq.trans ?_ (Hs.repr_smul c _).symm
    filter_upwards [(assemble_mem v).repr_toHs ℝ,
      ae_all_iff.mpr fun i => Hs.repr_smul c (v i)] with x hv he
    rw [Pi.smul_apply,hv]
    exact PiLp.ext fun i => he i

theorem build_ae (v : Fin 3 → Scalar) :
    Hs.repr (buildColumn v) =ᵐ[vol ⊤] assemble v :=
  (assemble_mem v).repr_toHs ℝ

theorem read_build (v : Fin 3 → Scalar) (i : Fin 3) : read i (buildColumn v) = v i := by
  apply Hs.ext
  refine (read_ae i _).trans ?_
  exact (build_ae v).mono fun _ he => congrArg (fun z : X => z i) he

theorem build_sq (v : Fin 3 → Scalar) : ‖buildColumn v‖^2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [← read_sq]
  simp only [read_build]

variable (L : Source →L[ℝ] Scalar)

/-- Scalar Laplace equation for every representative selected by the inverse. -/
def Inverts (L : Source →L[ℝ] Scalar) : Prop :=
  ∀ f : Source, (fun x => ∑ i, hessian ⊤ (Hs.repr (L f)) x i i) =ᵐ[volume] Hs.repr f

def projectLinear : Column →ₗ[ℝ] Column :=
  buildColumn.comp (LinearMap.pi fun j => L.toLinearMap.comp (source j))

theorem project_apply (Z : Column) :
    projectLinear L Z = buildColumn (fun j => L (source j Z)) := rfl

theorem project_le (Z : Column) : ‖projectLinear L Z‖ ≤ ‖L‖ * Real.sqrt 3 * ‖Z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [project_apply,build_sq,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (source_sq Z) (sq_nonneg ‖L‖))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2).trans_eq (mul_pow _ _ 2)

def project : Column →L[ℝ] Column :=
  (projectLinear L).mkContinuous (‖L‖ * Real.sqrt 3) (project_le L)

theorem project_norm (hL : ‖L‖ ≤ 7) : ‖project L‖ ≤ 7 * Real.sqrt 3 :=
  (ContinuousLinearMap.opNorm_le_bound (project L) (by positivity : 0 ≤ ‖L‖ * Real.sqrt 3)
    (project_le L)).trans (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _))

theorem project_bound (hL : ‖L‖ ≤ 7) : ‖project L‖ ≤ 18 := by
  apply (project_norm L hL).trans
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem project_read (Z : Column) (j : Fin 3) : read j (project L Z) = L (source j Z) :=
  read_build (fun i => L (source i Z)) j

theorem project_equation (hL : Inverts L) (Z : Column) (j : Fin 3) :
    (fun x => ∑ i, hessian ⊤ (Hs.repr (read j (project L Z))) x i i) =ᵐ[volume]
      (fun x => ∑ i, hessian ⊤ (fun y => Hs.repr Z y i) x i j) := by
  rw [project_read]
  exact (hL _).trans (by simpa only [vol_top] using source_ae j Z)

end Curvature.Weighted.Anchored
