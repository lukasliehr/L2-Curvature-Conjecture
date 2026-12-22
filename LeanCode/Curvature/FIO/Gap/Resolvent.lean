import Curvature.FIO.Gap.Cayley
import Curvature.FIO.Gap.Multiplier

/-!
# Resolvents on positive intervals

In `fio:gap` apply the squared-norm identity on L² itself. Its proof
uses the real-valuedness of the multiplier and the exact square root.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.FIO.Gap.Multiplier
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {a A R : ℝ}
    (r : Multiplier μ a A)

theorem norm_identity (R : ℝ) (u : Lp ℂ 2 μ) :
    4 * R * ‖r.sqrt.op u‖ ^ 2 =
      ‖(R:ℂ) • u + r.op u‖ ^ 2 - ‖(R:ℂ) • u - r.op u‖ ^ 2 := by
  have he : ⟪u,r.op u⟫_ℂ = ⟪r.sqrt.op u,r.sqrt.op u⟫_ℂ := by
    rw [r.sqrt.symmetric,r.sqrt_sq]
  have hr : RCLike.re ⟪(R:ℂ) • u,r.op u⟫_ℂ = R * ‖r.sqrt.op u‖ ^ 2 := by
    rw [inner_smul_left,he,← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (conj (R:ℂ) * _).re = _
    rw [Complex.conj_ofReal,Complex.re_ofReal_mul]
    rfl
  rw [norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),hr]
  ring

theorem contraction (hR : A ≤ R) (u : Lp ℂ 2 μ) :
    ‖(R:ℂ) • u - r.op u‖ ≤ (R-a)/(R+a) * ‖(R:ℂ) • u + r.op u‖ := by
  have hpos := r.upper_pos.trans_le hR
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [r.range,r.op_ae u,Lp.coeFn_smul (R:ℂ) u,
    Lp.coeFn_add ((R:ℂ) • u) (r.op u),Lp.coeFn_sub ((R:ℂ) • u) (r.op u)]
    with x hx hr hs ha hb
  rw [ha,hb,Pi.add_apply,Pi.sub_apply,hr,hs,Pi.smul_apply,smul_eq_mul,← sub_mul,← add_mul,
    ← Complex.ofReal_add,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (hx.2.trans hR)),
    Real.norm_of_nonneg (add_pos hpos (r.pos.trans_le hx.1)).le,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos hpos r.pos)]
  linarith only [mul_le_mul_of_nonneg_left hx.1 hpos.le]

def resolve (hR : A ≤ R) := (r.shift R (r.upper_pos.trans_le hR)).inv.op

theorem resolve_spec (hR : A ≤ R) (f : Lp ℂ 2 μ) :
    (R:ℂ) • r.resolve hR f + r.op (r.resolve hR f) = f ∧
    ‖(R:ℂ) • r.resolve hR f - r.op (r.resolve hR f)‖ ≤ (R-a)/(R+a) * ‖f‖ ∧
    4 * R * ‖r.sqrt.op (r.resolve hR f)‖ ^ 2 =
      ‖f‖ ^ 2 - ‖(R:ℂ) • r.resolve hR f - r.op (r.resolve hR f)‖ ^ 2 := by
  have he : (R:ℂ) • r.resolve hR f + r.op (r.resolve hR f) = f := by
    rw [← r.shift_apply R (r.upper_pos.trans_le hR)]
    exact (r.shift R (r.upper_pos.trans_le hR)).op_inv f
  refine ⟨he,?_,?_⟩
  · simpa only [he] using r.contraction hR (r.resolve hR f)
  · simpa only [he] using r.norm_identity R (r.resolve hR f)

include r in
theorem ratio (hR : A ≤ R) : (R-a)/(R+a) ∈ Ico (0:ℝ) 1 := by
  have hp := add_pos (r.upper_pos.trans_le hR) r.pos
  exact ⟨div_nonneg (sub_nonneg.mpr (r.ordered.trans hR)) hp.le,
    (div_lt_one hp).mpr (by linarith [r.pos])⟩

theorem cayley (hR : A ≤ R) : Cayley r.op r.sqrt.op R :=
  ⟨_,r.ratio hR,fun f => ⟨_,r.resolve_spec hR f⟩⟩

end Curvature.FIO.Gap.Multiplier
