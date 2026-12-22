import Curvature.Optical.Bootstrap.Joint.Operator.Basic
import Curvature.Optical.Bootstrap.Joint.Iteration
import Curvature.Optical.Bootstrap.Joint.Path.Rays

/-!
# The integral operator on the two bulk classes

For step 4 of `st:fd112-2:mass`, additivity and scalar multiplication
of the sources hold almost everywhere on the slab. The primitive
identities therefore hold at every time on a common set of good rays.
The paired map contracts the product norm and the mixed Fourier sum.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (Cutoff slab primitive)
open Resolvent (Slab mixed mixed_congr)

variable {C : Cutoff} {s : ℝ} {K : ℝ≥0∞}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace Response

variable {f : System s → PlaneEvent → V} (hf : Response C s f K)

include hf in
theorem path (x : System s) : Path s (primitive s (f x)) := by
  have hm := hf.measurable x
  exact path_of_classical
    ((Sharp.primitive_measurable s hm.stronglyMeasurable_mk).aestronglyMeasurable.congr
      (bulk_of_rays (Sharp.primitive_congr hm.ae_eq_mk.symm))) (output_classical (hf.output x))

def op : System s →ₗ[ℝ] Slab s V where
  toFun x := (hf.path x).mem.toLp _
  map_add' x y := by
    have hu := (hf.path x).mem
    have hv := (hf.path y).mem
    apply Lp.ext
    refine (hf.path (x+y)).mem.coeFn_toLp.trans ?_
    exact (bulk_of_rays (Sharp.primitive_congr (hf.add x y))).trans
      ((output_primitive_add_ae (hf.output x) (hf.output y)).trans
        ((hu.coeFn_toLp.add hv.coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm))
  map_smul' c x := by
    have hu := (hf.path x).mem
    apply Lp.ext
    refine (hf.path (c • x)).mem.coeFn_toLp.trans ?_
    exact (bulk_of_rays (Sharp.primitive_congr (hf.smul c x))).trans
      ((output_primitive_smul_ae (hf.output x) c).trans
        ((hu.coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul _ _).symm))

theorem op_ae (x : System s) : ⇑(hf.op x) =ᵐ[slab s] primitive s (f x) :=
  (hf.path x).mem.coeFn_toLp

theorem op_norm (x : System s) : ‖hf.op x‖ₑ ≤ K * ‖x‖ₑ := by
  rw [Lp.enorm_def,eLpNorm_congr_ae (hf.op_ae x)]
  exact hf.norm x

theorem op_mixed (hs : s ∈ Ioc 0 1) (x : System s) (hx : size C x < ⊤) :
    mixed C s (hf.op x) ≤ K * size C x :=
  (mixed_congr C (hf.op_ae x)).trans_le
    (((hf.path x).mixed_le C hs).trans (hf.fourier x hx))

theorem op_half (hK : 2*K ≤ 1/2) (x : System s) : ‖hf.op x‖ ≤ (1/2:ℝ) * ‖x‖ := by
  rw [two_mul] at hK
  have he := (hf.op_norm x).trans (mul_le_mul_left (le_add_self.trans hK) ‖x‖ₑ)
  have hh := ENNReal.toReal_mono (by finiteness) he
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    toReal_enorm] using hh

end Response

theorem solve {f : System s → PlaneEvent → One} {g : System s → PlaneEvent → ℝ}
    (hs : s ∈ Ioc 0 1) (hf : Response C s f K) (hg : Response C s g K)
    (hK : 2*K ≤ 1/2) {x b : System s} (hx : x = b + (hf.op x,hg.op x))
    (hb : size C b < ⊤) : size C x ≤ 2 * size C b ∧ size C x < ⊤ := by
  let T : System s →ₗ[ℝ] System s := hf.op.prod hg.op
  have ht (y : System s) : ‖T y‖ ≤ (1/2:ℝ) * ‖y‖ :=
    max_le (hf.op_half hK y) (hg.op_half hK y)
  have hm (y : System s) (hy : size C y < ⊤) : size C (T y) ≤ (1/2:ℝ≥0∞) * size C y := by
    refine (add_le_add (hf.op_mixed hs y hy) (hg.op_mixed hs y hy)).trans ?_
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_left hK _
  have he := iteration C (T := T) hx ht hm hb
  exact ⟨he,he.trans_lt (ENNReal.mul_lt_top (by norm_num) hb)⟩

end Curvature.Optical.Bootstrap.Joint
