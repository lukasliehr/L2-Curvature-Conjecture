import Curvature.Analysis.CalderonZygmund.Frozen.Components

/-!
# The two consistent frozen operators

For `st:cz-b:frozen`, the L² operator and each Lᵖ realization take
values in the space of Hilbert arrays. The formula for one operator
contains the same square root and the same two coordinate changes
as the formula for the other.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

abbrev Arrays (q : ℝ≥0∞) := Lp Hessian q (volume : Measure X)

namespace Data
variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

section Linear
variable {q : ℝ≥0∞} [Fact (1 ≤ q)] (F : Family q)

def linear : Scalar q →ₗ[ℂ] Arrays q where
  toFun f := (h.array_mem F f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (h.array_mem F (f+g)).coeFn_toLp.trans ?_
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    apply EventuallyEq.trans _ ((h.array_mem F f).coeFn_toLp.symm.add
      (h.array_mem F g).coeFn_toLp.symm)
    have he (i j) : ⇑(h.components F i j (f+g)) =ᵐ[volume]
        (⇑(h.components F i j f) + ⇑(h.components F i j g)) := by
      rw [map_add]
      exact Lp.coeFn_add _ _
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))] with x hx
    exact PiLp.ext fun k => hx k.1 k.2
  map_smul' c f := by
    apply Lp.ext
    refine (h.array_mem F (c • f)).coeFn_toLp.trans ?_
    apply EventuallyEq.trans _ (Lp.coeFn_smul c _).symm
    apply EventuallyEq.trans _ ((h.array_mem F f).coeFn_toLp.symm.const_smul c)
    have he (i j) : ⇑(h.components F i j (c • f)) =ᵐ[volume]
        c • ⇑(h.components F i j f) := by
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))] with x hx
    exact PiLp.ext fun k => hx k.1 k.2

theorem linear_ae (f : Scalar q) :
    ⇑(h.linear F f) =ᵐ[volume] h.array F f := (h.array_mem F f).coeFn_toLp

def bounded (M : ℝ) (hm : 0 ≤ M)
    (ht : ∀ f, eLpNorm (h.array F f) q volume ≤ ENNReal.ofReal M * ‖f‖ₑ) :
    Scalar q →L[ℂ] Arrays q :=
  (h.linear F).mkContinuous M (fun f => by
    rw [Lp.norm_def,eLpNorm_congr_ae (h.linear_ae F f)]
    apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hm (norm_nonneg _))
    rw [ENNReal.ofReal_mul hm,ofReal_norm]
    exact ht f)

end Linear

theorem bound_two (f : L2) :
    eLpNorm (h.array T f) 2 volume ≤ ENNReal.ofReal lam⁻¹ * ‖f‖ₑ := by
  have he (g : L2) : eLpNorm (pack (fun i j => T i j g)) 2 volume ≤ 1 * ‖g‖ₑ :=
    (T_array_isometry g).trans_le (one_mul _).symm.le
  simpa only [mul_one] using h.estimate T he f

def two : L2 →L[ℂ] Arrays 2 :=
  h.bounded T lam⁻¹ (inv_nonneg.mpr h.positive.le) h.bound_two

theorem two_ae (f : L2) : ⇑(h.two f) =ᵐ[volume] h.array T f := h.linear_ae T f

variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)

theorem bound (f : LP p) :
    eLpNorm (h.array (Tlp hp) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Localization.constant p lam Λ) * ‖f‖ₑ := by
  rw [Localization.constant,ENNReal.ofReal_mul (inv_nonneg.mpr h.positive.le)]
  exact h.estimate _ (Localization.hessian_bound hp) f

def operator : LP p →L[ℂ] Arrays (ENNReal.ofReal p) :=
  h.bounded (Tlp hp) _ (Localization.constant_pos h.positive p Λ).le (h.bound hp)

theorem operator_ae (f : LP p) :
    ⇑(h.operator hp f) =ᵐ[volume] h.array (Tlp hp) f := h.linear_ae _ f

theorem norm_operator : ‖h.operator hp‖ ≤ Localization.constant p lam Λ :=
  ContinuousLinearMap.opNorm_le_bound _ (Localization.constant_pos h.positive p Λ).le
    (fun f => by
      rw [Lp.norm_def,eLpNorm_congr_ae (h.operator_ae hp f)]
      apply ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (Localization.constant_pos h.positive p Λ).le (norm_nonneg _))
      rw [ENNReal.ofReal_mul (Localization.constant_pos h.positive p Λ).le,ofReal_norm]
      exact h.bound hp f)

theorem compatible {f : LP p} {g : L2} (he : ⇑f =ᵐ[volume] g) :
    h.array (Tlp hp) f =ᵐ[volume] h.array T g := by
  have hu : ⇑(pull h.coordinates _ f) =ᵐ[volume] pull h.coordinates 2 g :=
    (pull_ae _ _).trans (((quasi h.coordinates).ae_eq_comp he).trans (pull_ae _ _).symm)
  have ht (i j : Fin 3) := Tlp_ae hp i j _ _ hu
  refine (h.formula _ _).trans (EventuallyEq.trans ?_ (h.formula T g).symm)
  filter_upwards [(quasi h.coordinates.symm).ae
    (ae_all_iff.mpr fun i => ae_all_iff.mpr (ht i))] with x hx
  exact congrArg (sandwich h.root⁻¹) (PiLp.ext fun k => hx k.1 k.2)

theorem agreement {f : LP p} {g : L2} (he : ⇑f =ᵐ[volume] g) :
    ⇑(h.operator hp f) =ᵐ[volume] h.two g :=
  (h.operator_ae hp f).trans ((h.compatible hp he).trans (h.two_ae g).symm)

end Data
end Curvature.Elliptic.CZ.Frozen
