import Curvature.Optical.Bootstrap.Joint.Operator.Basic
import Curvature.Optical.Bootstrap.Joint.Path

/-!
# Linear combinations in the two transport rows

For step 4 of `st:fd112-2:mass`, combine the two estimates on
the same representative. The source remains linear in the input
classes and the primitive remains continuous up to the caps.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Response

open Sharp (Cutoff slab primitive)

variable {s : ℝ} {a b : ℝ≥0∞} {C : Cutoff} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f g : System s → PlaneEvent → V}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

theorem mono (hf : Response C s f a) (hle : a ≤ b) : Response C s f b :=
  ⟨hf.output,hf.measurable,hf.add,hf.smul,fun y =>
    (hf.norm y).trans (mul_le_mul_left hle _),fun y hy =>
    (hf.fourier y hy).trans (mul_le_mul_left hle _)⟩

theorem estimate (hf : Response C s f a) (y : System s) (hy : size C y < ⊤) :
    Estimate C s (f y) (a * size C y) := ⟨hf.output y,hf.fourier y hy⟩

theorem plus (hf : Response C s f a) (hg : Response C s g b) :
    Response C s (fun y => f y + g y) (a+b) := by
  refine ⟨fun y => output_add (hf.output y) (hg.output y),
    fun y => (hf.measurable y).add (hg.measurable y),fun x y => ?_,fun c y => ?_,
    fun y => ?_,fun y hy => ?_⟩
  · exact ((hf.add x y).add (hg.add x y)).trans (.of_forall fun _ => add_add_add_comm _ _ _ _)
  · exact ((hf.smul c y).add (hg.smul c y)).trans (EventuallyEq.of_eq (smul_add c _ _).symm)
  · rw [eLpNorm_congr_ae (output_primitive_add_ae (hf.output y) (hg.output y)),add_mul]
    exact (eLpNorm_add_le (output_path' (hf.output y)).mem.1 (output_path' (hg.output y)).mem.1
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add (hf.norm y) (hg.norm y))
  rw [add_mul]
  exact ((hf.estimate y hy).add (hg.estimate y hy)).bound

theorem scale (hf : Response C s f a) (r : ℝ) :
    Response C s (fun y => r • f y) (ENNReal.ofReal |r| * a) := by
  refine ⟨fun y => output_smul (hf.output y) r,
    fun y => (hf.measurable y).const_smul r,fun x y => ?_,fun c y => ?_,
    fun y => ?_,fun y hy => ?_⟩
  · exact ((hf.add x y).const_smul r).trans (EventuallyEq.of_eq (smul_add r _ _))
  · exact ((hf.smul c y).const_smul r).trans (EventuallyEq.of_eq (smul_comm r c _))
  · rw [eLpNorm_congr_ae (output_primitive_smul_ae (hf.output y) r),
      eLpNorm_const_smul,← Real.norm_eq_abs,ofReal_norm,mul_assoc]
    exact mul_le_mul_right (hf.norm y) _
  rw [mul_assoc]
  exact ((hf.estimate y hy).smul r).bound

theorem neg (hf : Response C s f a) : Response C s (fun y => -f y) a := by
  simpa only [neg_one_smul,abs_neg,abs_one,ENNReal.ofReal_one,one_mul] using hf.scale (-1)

theorem sub (hf : Response C s f a) (hg : Response C s g b) :
    Response C s (fun y => f y - g y) (a+b) := by
  simp only [sub_eq_add_neg]
  exact hf.plus hg.neg

end Curvature.Optical.Bootstrap.Joint.Response
