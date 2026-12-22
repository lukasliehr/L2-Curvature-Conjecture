import Curvature.FIO.Gap.Form
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real positive multipliers on complex L²

For `fio:gap`, both operator estimates use the a.e. interval.
A chosen measurable representative need not satisfy the estimates
at any of its exceptional points.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.FIO.Gap

structure Multiplier {α : Type*} [MeasurableSpace α] (μ : Measure α) (a A : ℝ) where
  val : α → ℝ
  measurable : Measurable val
  range : ∀ᵐ x ∂μ, val x ∈ Icc a A
  pos : 0 < a
  ordered : a ≤ A

namespace Multiplier
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {a A b B : ℝ}
    (r : Multiplier μ a A)

include r in
theorem upper_pos : 0 < A := r.pos.trans_le r.ordered

theorem mem : MemLp (fun x => (r.val x : ℂ)) ⊤ μ := by
  refine memLp_top_of_bound (Complex.measurable_ofReal.comp r.measurable).aestronglyMeasurable A ?_
  filter_upwards [r.range] with x hx
  rw [Complex.norm_real,Real.norm_of_nonneg (r.pos.le.trans hx.1)]
  exact hx.2

def op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (r.mem.toLp _)

theorem op_ae (f : Lp ℂ 2 μ) : ⇑(r.op f) =ᵐ[μ] fun x => (r.val x : ℂ) * f x := by
  have he := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (r.mem.toLp _) f
  filter_upwards [he,r.mem.coeFn_toLp] with x hx h'
  exact hx.trans (by rw [h']; rfl)

theorem op_norm : ‖r.op‖ ≤ A := by
  refine r.op.opNorm_le_bound r.upper_pos.le fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [r.range,r.op_ae f] with x hx he
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (r.pos.le.trans hx.1)]
  exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)

theorem gap_norm :
    ‖(A:ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) - r.op‖ ≤ A-a := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr r.ordered)
    fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  change ∀ᵐ x ∂μ, ‖((A:ℂ) • f - r.op f) x‖ ≤ _
  filter_upwards [r.range,r.op_ae f,Lp.coeFn_sub ((A:ℂ) • f) (r.op f),Lp.coeFn_smul (A:ℂ) f]
    with x hx he hm hn
  rw [hm,Pi.sub_apply,hn,Pi.smul_apply,smul_eq_mul,he,← sub_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hx.1 _) (norm_nonneg _)

def sqrt : Multiplier μ (Real.sqrt a) (Real.sqrt A) where
  val x := Real.sqrt (r.val x)
  measurable := r.measurable.sqrt
  range := r.range.mono fun _ hx => ⟨Real.sqrt_le_sqrt hx.1,Real.sqrt_le_sqrt hx.2⟩
  pos := Real.sqrt_pos.mpr r.pos
  ordered := Real.sqrt_le_sqrt r.ordered

def inv : Multiplier μ A⁻¹ a⁻¹ where
  val x := (r.val x)⁻¹
  measurable := r.measurable.inv
  range := r.range.mono fun _ hx =>
    ⟨inv_anti₀ (r.pos.trans_le hx.1) hx.2,
      inv_anti₀ r.pos hx.1⟩
  pos := inv_pos.mpr r.upper_pos
  ordered := inv_anti₀ r.pos r.ordered

def shift (R : ℝ) (hR : 0 < R) : Multiplier μ (R+a) (R+A) where
  val x := R + r.val x
  measurable := measurable_const.add r.measurable
  range := r.range.mono fun _ hx => ⟨add_le_add_right hx.1 _,add_le_add_right hx.2 _⟩
  pos := add_pos hR r.pos
  ordered := add_le_add_right r.ordered _

theorem commute (s : Multiplier μ b B) (f : Lp ℂ 2 μ) :
    r.op (s.op f) = s.op (r.op f) := by
  apply Lp.ext
  filter_upwards [r.op_ae (s.op f),s.op_ae (r.op f),r.op_ae f,s.op_ae f] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

theorem inv_op (f : Lp ℂ 2 μ) : r.inv.op (r.op f) = f := by
  apply Lp.ext
  filter_upwards [r.range,r.inv.op_ae (r.op f),r.op_ae f] with x hx h₁ h₂
  rw [h₁,h₂]
  change ((r.val x)⁻¹ : ℝ) * ((r.val x : ℂ) * f x) = _
  rw [Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr
    (r.pos.trans_le hx.1).ne')]

theorem op_inv (f : Lp ℂ 2 μ) : r.op (r.inv.op f) = f := by
  rw [r.commute,r.inv_op]

theorem sqrt_sq (f : Lp ℂ 2 μ) : r.sqrt.op (r.sqrt.op f) = r.op f := by
  apply Lp.ext
  filter_upwards [r.range,r.sqrt.op_ae (r.sqrt.op f),r.sqrt.op_ae f,r.op_ae f]
    with x hx h₁ h₂ h₃
  rw [h₁,h₂,h₃,← mul_assoc,← Complex.ofReal_mul,← sq]
  change ((Real.sqrt (r.val x))^2 : ℝ) * f x = _
  rw [Real.sq_sqrt (r.pos.le.trans hx.1)]

theorem op_inv_sqrt (f : Lp ℂ 2 μ) : r.op (r.sqrt.inv.op f) = r.sqrt.op f := by
  rw [← r.sqrt_sq,r.sqrt.op_inv]

theorem inv_sqrt_op (f : Lp ℂ 2 μ) : r.sqrt.inv.op (r.op f) = r.sqrt.op f := by
  rw [r.sqrt.inv.commute,r.op_inv_sqrt]

theorem symmetric (f g : Lp ℂ 2 μ) :
    ⟪r.op f,g⟫_ℂ = ⟪f,r.op g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [r.op_ae f,r.op_ae g] with x hf hg
  rw [hf,hg,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right]
  simp

theorem shift_apply (R : ℝ) (hR : 0 < R) (u : Lp ℂ 2 μ) :
    (r.shift R hR).op u = (R:ℂ) • u + r.op u := by
  apply Lp.ext
  filter_upwards [(r.shift R hR).op_ae u,r.op_ae u,Lp.coeFn_add ((R:ℂ) • u) (r.op u),
    Lp.coeFn_smul (R:ℂ) u] with x he hr ha hs
  rw [he,ha,Pi.add_apply,hs,hr,Pi.smul_apply,smul_eq_mul]
  change ((R+r.val x:ℝ):ℂ) * u x = _
  rw [Complex.ofReal_add,add_mul]

end Multiplier
end Curvature.FIO.Gap
