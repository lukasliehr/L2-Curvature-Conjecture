import Curvature.Optical.Bootstrap.WeakRay.Bound
import Curvature.Optical.Bootstrap.WeakRay.Fourier
import Curvature.Optical.Bootstrap.WeakRay.Integrated
import Curvature.Optical.Bootstrap.WeakRay.Geometry
import Curvature.Optical.Bootstrap.WeakRay.Terminal

/-!
# Spatial derivatives of the terminal integral

Use the equation on the full plane in `st:fd112-2:weak-ray`. The two
terms that differentiate the cutoff are equal. Their common input is
a bounded energy multiplier on the original list, with no derivative
on the primitive or on the bulk error.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff slab time Q kernelConstant)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Resolvent (mixed gradient)
open Sobolev (Gradient axis L2Class)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {F : PlaneEvent → ListSpace r}
    {P G : PlaneEvent → Gradient 2 (ListSpace r)} {θ : X → ℝ} {a : Fin 2}

local notation "Iᵣ" => ListSpace r
local notation "Gᵣ" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

def integrand (θ : X → ℝ) (F : PlaneEvent → Iᵣ) (a : Fin 2) (z : PlaneEvent) :=
  fderiv ℝ (fun x => A.setting.n (z.1,x) * ‖θ x • F (z.1,x)‖^2) z.2 (axis a)

private theorem paired {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Y P G : PlaneEvent → E}
    (hs : 0 < s) (hy : energy s Y < ⊤) (hq : Q s Y < ⊤) (hp : energy s P < ⊤)
    (hg : mixed C s G < ⊤) {u : PlaneEvent → E} (hw : Hodge.WeakTime s P (u - G)) :
    TerminalBound C s (fun z => ⟪Y z,u z⟫_ℝ)
      (ENNReal.ofReal (terminalCost E) * (energy s Y + Q s Y) * (energy s P + mixed C s G)) := by
  have hd := derivative_terminal C hs hy hp hw
  have hc := coefficient_terminal C hs hy hq hg
  rw [mul_add _ (energy s P)]
  refine ((hd.add hc).mono (add_le_add (mul_le_mul_left (mul_le_mul_right le_self_add _) _)
    le_rfl)).congr_ae (.of_forall fun z => ?_)
  simp only [Pi.add_apply,Pi.sub_apply,inner_sub_right,sub_add_cancel]

def expense (r : ℕ) (d e l c : ℝ≥0∞) :=
  2 * (ENNReal.ofReal (terminalCost (Gradient 2 (ListSpace r))) * c) +
    ENNReal.ofReal (terminalCost (Gradient 2 (ListSpace r))) * c * d +
    2 * (ENNReal.ofReal (terminalCost (ListSpace r)) * l * e)

theorem integrand_bound {K : ℝ} {c : ℝ≥0∞} (hθ : Localizer K θ s r)
    (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (hf : energy s F < ⊤) (hp : energy s P < ⊤) (hg : mixed C s G < ⊤)
    (hw : Hodge.WeakTime s P (Resolvent.gradient A F - G)) (a : Fin 2)
    (ht : energy s (testField A θ F a) + Q s (testField A θ F a) < ⊤)
    (ht' : energy s (testField A θ F a) + Q s (testField A θ F a) ≤
      c * (dataSize C s F P G + Q s (weighted θ F))) :
    TerminalBound C s (integrand A θ F a)
      (expense r (dnFactor K₀ r) (edgeFactor K₀ K) (ENNReal.ofReal K + 1) c *
        (dataSize C s F P G + Q s (weighted θ F)) * dataSize C s F P G) := by
  let b := dataSize C s F P G
  let q := Q s (weighted θ F)
  have he : energy s F ≤ b := le_trans le_self_add le_self_add
  have hx : energy s P + mixed C s G ≤ b := by unfold b dataSize; rw [add_assoc]; exact le_add_self
  have hdn := dn_mixed A hf
  have hed := edge_mixed A hθ hf a
  have h₁ := (paired A.duration (ENNReal.add_lt_top.mp ht).1 (ENNReal.add_lt_top.mp ht).2
    hp hg hw).smul 2
  have h₂ := coefficient_terminal C A.duration (ENNReal.add_lt_top.mp ht).1
    (ENNReal.add_lt_top.mp ht).2 (hdn.trans_lt (ENNReal.mul_lt_top
      (by unfold dnFactor; finiteness) hf))
  have hq := (terminal_bounds A hθ.smooth hθ.compact hθ.range hF hf).1
  have hb := (hθ.bound hf).1
  have h₃ := (coefficient_terminal C A.duration
    (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)) hq
    (hed.trans_lt (ENNReal.mul_lt_top (by unfold edgeFactor; finiteness) hf))).smul 2
  have hv : energy s (weighted θ F) + q ≤ (ENNReal.ofReal K + 1) * (b + q) := by
    rw [add_mul,one_mul]
    exact add_le_add (hb.trans (mul_le_mul_right (he.trans le_self_add) _)) le_add_self
  refine (((h₁.sub h₂).add h₃).congr_ae ?_).mono ?_
  · filter_upwards [RaySup.mem_strip s] with z hz
    rw [integrand,spatial_derivative A hθ.smooth hF hz]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply',weighted,edge,smul_eq_mul,
      real_inner_smul_right]
    ring
  simp only [abs_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_ofNat]
  refine (add_le_add (add_le_add (mul_le_mul_right (mul_le_mul'
    (mul_le_mul_right ht' _) hx) _) (mul_le_mul' (mul_le_mul_right ht' _)
    (hdn.trans (mul_le_mul_right he _)))) (mul_le_mul_right (mul_le_mul'
    (mul_le_mul_right hv _) (hed.trans (mul_le_mul_right he _))) _)).trans_eq ?_
  unfold expense
  dsimp only [b,q]
  ring

end Curvature.Optical.Bootstrap.WeakRay
