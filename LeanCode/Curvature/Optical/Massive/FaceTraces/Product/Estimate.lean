import Curvature.Optical.Massive.FaceTraces.Product.Weak

/-!
# First-order tensor product estimate on a single slice

For `st:fd110-1:face-traces`, use the bounded block input against
the order-one spatial derivative of the covector. The other product
uses the two quartic bounds. All three terms use the same physical
section.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis HasWeakGradient HasWeakDeriv classicalGradient)
open Sharp.PlaneSobolev (C C_pos real_four)
open Slice (half)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def bulkTensorCost := 2 + C (1/2)

theorem bulkTensorCost_nonneg : 0 ≤ bulkTensorCost :=
  add_nonneg (by norm_num) (C_pos half).le

namespace Product

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {f : X → X} {z : Z} {z₁ : Z₁}
    {B : ℝ} {u : V W} {g : H (G W)}

omit [CompleteSpace W] in
theorem measurable {v : X → W} {d : X → G W} (hw : HasWeakGradient ⊤ v d) :
    AEStronglyMeasurable d volume := by
  have hm (i : Fin 2) : AEStronglyMeasurable (fun x => d x i) volume := by
    simpa only [Opens.coe_top,Measure.restrict_univ] using (hw.2 i).target.aestronglyMeasurable
  have he : d = fun x => Block.insert (axis 0) (d x 0) + Block.insert (axis 1) (d x 1) := by
    funext x
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Block.insert_axis]
  rw [he]
  exact ((Block.insert (axis 0)).continuous.comp_aestronglyMeasurable (hm 0)).add
    ((Block.insert (axis 1)).continuous.comp_aestronglyMeasurable (hm 1))

theorem value_estimate (hz : ⇑(value z) =ᵐ[volume] f)
    (he : Hs.realPhysical zero_le_one z₁ = value z)
    (hu : eLpNorm (Hs.physical zero_le_one u) ⊤ volume ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    MemLp (fun x => Block.insert (f x) (Hs.physical zero_le_one u x)) 2 volume ∧
    lpNorm (fun x => Block.insert (f x) (Hs.physical zero_le_one u x)) 2 volume ≤ ‖z₁‖*B := by
  let v := Hs.physical zero_le_one u
  have htop : ∀ᵐ x ∂volume, ‖v x‖ ≤ B := by
    rw [eLpNorm_exponent_top] at hu
    filter_upwards [enorm_ae_le_eLpNormEssSup v volume] with x hx
    exact (toReal_enorm _).symm.trans_le ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hx.trans hu)).trans_eq (ENNReal.toReal_ofReal hB))
  have hm : AEStronglyMeasurable (fun x => Block.insert (f x) (v x)) volume :=
    (pair_estimate z u).1.1.congr (hz.mono fun x hx => congrArg (fun y => Block.insert y (v x)) hx)
  have hr : ‖value z‖ ≤ ‖z₁‖ := by
    obtain ⟨q,hq⟩ := Hs.real_exists_gradient z₁
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Hs.real_norm_one_sq hq,he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hv : ∀ᵐ x ∂volume, ‖Block.insert (f x) (v x)‖ ≤ B * ‖value z x‖ := by
    filter_upwards [htop,hz] with x hx hy
    rw [insert_norm,hy,mul_comm B]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have h := Slice.Morrey.bounded_lp hm (Lp.memLp (value z)) hB hv
  rw [Slice.Morrey.lp_two] at h
  exact ⟨h.1,h.2.trans ((mul_le_mul_of_nonneg_left hr hB).trans_eq (mul_comm _ _))⟩

theorem derivative_estimate (hf : ContDiff ℝ ∞ f) (hz : ⇑(value z) =ᵐ[volume] f)
    (he : Hs.realPhysical zero_le_one z₁ = value z) (hB : 0 ≤ B)
    (hw : HasWeakGradient ⊤ (Hs.physical zero_le_one u) g)
    (hu : eLpNorm (Hs.physical zero_le_one u) ⊤ volume ≤ ENNReal.ofReal B)
    (hg : eLpNorm g 4 volume ≤ ENNReal.ofReal B) :
    let d := derivative f (Hs.physical zero_le_one u) g
    MemLp d 2 volume ∧ lpNorm d 2 volume ≤ (C (1/2)*‖z‖+‖z₁‖)*B := by
  intro d
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  let v := Hs.physical zero_le_one u
  obtain ⟨hd,hd'⟩ := gradient_mem hf (by rw [he]; exact hz)
  have he₁ : eLpNorm (fun x => ‖f x‖*‖g x‖) 2 volume ≤
      ENNReal.ofReal (C (1/2)*‖z‖*B) := by
    refine le_trans (eLpNorm_le_mul_of_ae_le_mul (p := 4) (q := 4)
      (Lp.aestronglyMeasurable (value z)) (Lp.aestronglyMeasurable g)
      zero_le_one (by filter_upwards [hz] with x hx; rw [one_mul,hx,Real.norm_of_nonneg (by positivity)])) ?_
    have hc := C_pos half
    rw [ENNReal.ofReal_one,one_mul,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hc.le,ofReal_norm]
    exact mul_le_mul' (real_four z) hg
  have he₂ : eLpNorm (fun x => ‖classicalGradient f x‖*‖v x‖) 2 volume ≤
      ENNReal.ofReal (‖z₁‖*B) := by
    refine le_trans (eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := ⊤) hd.1
      (Lp.aestronglyMeasurable v) zero_le_one
      (.of_forall fun x => by rw [one_mul,Real.norm_of_nonneg (by positivity)])) ?_
    rw [ENNReal.ofReal_one,one_mul,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm]
    exact mul_le_mul' hd' hu
  have hm : AEStronglyMeasurable d volume := measurable (product_weak hf hw)
  have hn : eLpNorm d 2 volume ≤ ENNReal.ofReal ((C (1/2)*‖z‖+‖z₁‖)*B) := by
    have hc := C_pos half
    rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_mono_real (derivative_bound f v g)).trans
      ((eLpNorm_add_le (hf.continuous.aestronglyMeasurable.norm.mul (Lp.aestronglyMeasurable g).norm)
        (hd.1.norm.mul (Lp.aestronglyMeasurable v).norm) (by norm_num)).trans (add_le_add he₁ he₂))
  refine ⟨⟨hm,hn.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [← toReal_eLpNorm hm]
  have hc := C_pos half
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hn

theorem single (hf : ContDiff ℝ ∞ f) (hz : ⇑(value z) =ᵐ[volume] f)
    (he : Hs.realPhysical zero_le_one z₁ = value z) (hB : 0 ≤ B)
    (hw : HasWeakGradient ⊤ (Hs.physical zero_le_one u) g)
    (hu : eLpNorm (Hs.physical zero_le_one u) ⊤ volume ≤ ENNReal.ofReal B)
    (hg : eLpNorm g 4 volume ≤ ENNReal.ofReal B) :
    ∃ w : V (G W), Hs.physical zero_le_one w = tensor z u ∧
      ‖w‖ ≤ bulkTensorCost * (‖z₁‖ + ‖z‖) * B := by
  obtain ⟨hv,hv'⟩ := value_estimate hz he hu hB
  obtain ⟨hd,hd'⟩ := derivative_estimate hf hz he hB hw hu hg
  obtain ⟨w,ew,hw'⟩ := Slice.Morrey.realize hv hd (product_weak hf hw)
  refine ⟨w,Lp.ext (ew.trans (EventuallyEq.trans ?_ (tensor_ae z u).symm)),
    hw'.trans ((add_le_add hv' hd').trans ?_)⟩
  · filter_upwards [hz] with x hx
    rw [pair,hx]
  · have hc := C_pos half
    unfold bulkTensorCost
    nlinarith only [show 0 ≤ C (1/2)*‖z₁‖*B by positivity,show 0 ≤ ‖z‖*B by positivity]

end Product
end Curvature.Optical.Massive.FaceTraces
