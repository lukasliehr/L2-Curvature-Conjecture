import Curvature.Analysis.CalderonZygmund.Interpolation.Doubling
import Curvature.Analysis.CalderonZygmund.Setting.Symbols

/-!
# Half-space signs and interpolation

Lemma 11.19 (`st:cz-a:interpolation`). At large exponents use
the first strictly larger dyadic power. Below two use self-adjointness
and bounded norming tests. Every inequality concerns the original
L² operator, with the exponent evaluated on its Borel representative.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Elliptic.CZ
open Interpolation

/-- Setting the single value at the origin to zero leaves the
operator unchanged, including in the case of the zero direction. -/
theorem sign_extend (v : X) :
    (Symbol.extend (fun ξ => sign v ξ.val)
      ((signSymbol v).measurable.comp measurable_subtype_coe) 1
      (fun ξ => (norm_sign v ξ.val).le)).op = (signSymbol v).op := by
  apply Symbol.op_ext
  have hn : ∀ᵐ ξ ∂(volume : Measure X), ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with ξ h
  exact Symbol.extend_apply _ _ _ _ ⟨ξ,h⟩

theorem sign_high {p : ℝ} (hp : 2 < p) (v : X) :
    Estimate (signSymbol v).op p (b p) := by
  obtain ⟨hn,hq⟩ := index_spec p
  intro f
  rw [b_high hp,upperB]
  exact (interpolate (estimate_two v) (dyadic v _ hn) hp hq (by positivity) f).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

theorem sign_bound {p : ℝ} (hp : 1 < p) (v : X) (f : L2) :
    eLpNorm ((signSymbol v).op f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (b p) * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases lt_trichotomy p 2 with hl|rfl|hl
  · refine testing hp _ (fun g _ _ _ hg => ?_)
    rw [sign_symmetric,b_dual hp hl]
    refine (pairing_bound hp f _).trans ?_
    refine (mul_le_mul_right (sign_high (dual_gt hp hl) v (hg.toLp g)) _).trans_eq ?_
    rw [eLpNorm_congr_ae hg.coeFn_toLp]
    ac_rfl
  · rw [b_two]
    exact estimate_two v f
  · exact sign_high hl v f

end Curvature.Elliptic.CZ
