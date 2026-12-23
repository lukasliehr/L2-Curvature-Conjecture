import Curvature.Coulomb.Restart.TranslationSobolev
import Curvature.Coulomb.Restart.ImplicitStep

/-!
# The weak gauge equation in coordinates

For Lemma `st:fd043-1:window-implicit`. The equation `∂ᵢ(qⁱʲ(∂ⱼv + Bⱼ(v,Γ))) = 0` is invariant
under simultaneous translation of `q`, `Γ` and `v`. On a leaf it is the fixed point equation of
the gauge map, and with the intrinsic inverse of a fixed leaf it is the zero set of a smooth map.
-/

open Filter MeasureTheory Set NormedSpace
open scoped ENNReal ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Elliptic (H1 Form L2Field)
open Sobolev.Homogeneous (gradientClosure)
open Connection.Buffer (Cb)
open Window (mulH value_mulH)
open Shift

/-- The weak equation `∂ᵢ(qⁱʲ(∂ⱼv + Bⱼ(v,Γ))) = 0`. -/
def gaugeEquation (q : Cb 1 Mat₃) (Γ : SkewH) (v : SkewX) : Prop :=
  (mulH (fluxAct Skew₃) q (gaugedClass v Γ)).value ∈ (gradientClosure ℝ Skew₃)ᗮ

section Translation

theorem shiftC_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : X) (q : Cb 1 E) :
    shiftC 1 (-z) (shiftC 1 z q) = q := Cb.ext (by
  rw [field_shiftC, field_shiftC]
  exact funext fun x => congrArg (Cb.field q) (neg_add_cancel_right x z))

theorem shiftC_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Cb 1 E) :
    shiftC 1 0 q = q := Cb.ext (by
  rw [field_shiftC]
  exact funext fun x => congrArg (Cb.field q) (add_zero x))

section Values

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem shiftH_neg (z : X) (F : H1 ℝ W) : shiftH (-z) (shiftH z F) = F := by
  refine H1.ext ((shiftH_value (-z) (shiftH z F)).trans ?_)
  rw [shiftH_value, shiftL_shiftL, neg_add_cancel, shiftL_zero]

theorem shiftH_origin (F : H1 ℝ W) : shiftH 0 F = F :=
  H1.ext ((shiftH_value 0 F).trans (shiftL_zero F.value))

theorem shiftH_ae (z : X) (F : H1 ℝ W) :
    ⇑(shiftH z F).value =ᵐ[volume] fun x => F.value (x + z) := by
  rw [shiftH_value]
  exact shiftL_ae z F.value

/-- Translation commutes with multiplication by a coefficient. -/
theorem mulH_shift {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] W →L[ℝ] G) (z : X) (q : Cb 1 E) (F : H1 ℝ W) :
    mulH B (shiftC 1 z q) (shiftH z F) = shiftH z (mulH B q F) := by
  refine H1.ext (Lp.ext ?_)
  filter_upwards [value_mulH B (shiftC 1 z q) (shiftH z F), shiftH_ae z F,
    shiftH_ae z (mulH B q F), ae_shift (value_mulH B q F) z] with x h₁ h₂ h₃ h₄
  exact (h₁.trans (congrArg (B (Cb.field q (x + z))) h₂)).trans (h₃.trans h₄).symm

end Values

/-- The pointwise formula for the flux of the gauge transformation. -/
def fluxFormula (φ : Skew₃) (Γ d : Form Skew₃) (j : Fin 3) : Mat₃ :=
  exp (-(φ : Mat₃)) * (Γ j : Mat₃) * exp (φ : Mat₃) +
    ((∫ r in (0:ℝ)..1, exp (-(r • (φ : Mat₃))) * (d j : Mat₃) * exp (r • (φ : Mat₃))) -
      (d j : Mat₃))

theorem skewFlux_formula (v : SkewX) (Γ : SkewH) : ∀ᵐ x, ∀ j, ((skewFlux v Γ).value x j : Mat₃) =
    fluxFormula (v.representative x) (Γ.value x) (v.gradient x) j := skewFlux_ae v Γ

theorem skewForm_ext {F G : Form Skew₃} {A : Fin 3 → Mat₃} (h₁ : ∀ j, (F j : Mat₃) = A j)
    (h₂ : ∀ j, (G j : Mat₃) = A j) : F = G :=
  PiLp.ext fun j => Subtype.ext ((h₁ j).trans (h₂ j).symm)

theorem fluxFormula_congr {φ φ' : Skew₃} {Γ Γ' d d' : Form Skew₃} (h : φ = φ') (h' : Γ = Γ')
    (h'' : d = d') : fluxFormula φ Γ d = fluxFormula φ' Γ' d' := by
  subst h h' h''
  rfl

theorem shiftX_gradient_ae (z : X) (v : SkewX) :
    ⇑(shiftX z v).gradient =ᵐ[volume] fun x => v.gradient (x + z) := by
  rw [shiftX_gradient]
  exact shiftL_ae z v.gradient

theorem skewFlux_shift_ae (z : X) (v : SkewX) (Γ : SkewH) :
    ⇑(skewFlux (shiftX z v) (shiftH z Γ)).value =ᵐ[volume]
      fun x => (skewFlux v Γ).value (x + z) := by
  have h₀ := shiftX_gradient_ae z v
  have h₁ := skewFlux_formula (shiftX z v) (shiftH z Γ)
  have h₂ := ae_shift_all (skewFlux_formula v Γ) z
  have h₃ := shiftH_ae z Γ
  filter_upwards [h₀, h₁, h₂, h₃] with x e₀ e₁ e₂ e₃
  exact skewForm_ext e₁ fun j => (e₂ j).trans
    (congrFun (fluxFormula_congr (shiftX_representative z v x) e₃ e₀) j).symm

/-- Translation commutes with the flux of the gauge transformation. -/
theorem skewFlux_shift (z : X) (v : SkewX) (Γ : SkewH) :
    skewFlux (shiftX z v) (shiftH z Γ) = shiftH z (skewFlux v Γ) :=
  H1.ext (Lp.ext ((skewFlux_shift_ae z v Γ).trans (shiftH_ae z (skewFlux v Γ)).symm))

theorem gaugedClass_shift (z : X) (v : SkewX) (Γ : SkewH) :
    gaugedClass (shiftX z v) (shiftH z Γ) = shiftH z (gaugedClass v Γ) :=
  (congrArg₂ (fun a b : SkewH => a + b) (dX_shift z v) (skewFlux_shift z v Γ)).trans
    ((shiftH z).map_add (dX Skew₃ v) (skewFlux v Γ)).symm

/-- The equation is invariant under simultaneous translation. -/
theorem gaugeEquation.shift {q : Cb 1 Mat₃} {Γ : SkewH} {v : SkewX} (h : gaugeEquation q Γ v)
    (z : X) : gaugeEquation (shiftC 1 z q) (shiftH z Γ) (shiftX z v) := by
  have he : mulH (fluxAct Skew₃) (shiftC 1 z q) (gaugedClass (shiftX z v) (shiftH z Γ)) =
      shiftH z (mulH (fluxAct Skew₃) q (gaugedClass v Γ)) :=
    (congrArg (mulH (fluxAct Skew₃) (shiftC 1 z q)) (gaugedClass_shift z v Γ)).trans
      (mulH_shift (fluxAct Skew₃) z q (gaugedClass v Γ))
  have hv := (congrArg H1.value he).trans (shiftH_value z _)
  exact (congrArg (· ∈ (gradientClosure ℝ Skew₃)ᗮ) hv).mpr (orthogonal_shift z h)

/-- The equation after a translation, moved back. -/
theorem gaugeEquation.back {q : Cb 1 Mat₃} {Γ : SkewH} {v : SkewX} {z : X}
    (h : gaugeEquation (shiftC 1 z q) (shiftH z Γ) v) : gaugeEquation q Γ (shiftX (-z) v) :=
  (congrArg₂ (fun q Γ => gaugeEquation q Γ (shiftX (-z) v)) (shiftC_neg z q)
    (shiftH_neg z Γ)).mp (h.shift (-z))

end Translation

section Inverse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem mulH_cancel {q q' : Cb 1 Mat₃} (h : ∀ x, Cb.field q' x * Cb.field q x = 1)
    (F : H1 ℝ (Form V)) : mulH (fluxAct V) q' (mulH (fluxAct V) q F) = F := by
  refine H1.ext (Lp.ext ?_)
  filter_upwards [value_mulH (fluxAct V) q' (mulH (fluxAct V) q F),
    value_mulH (fluxAct V) q F] with x h₁ h₂
  refine (h₁.trans (congrArg (fluxAct V (Cb.field q' x)) h₂)).trans ?_
  refine (fluxAct_mul (V := V) _ _ _).symm.trans ?_
  exact (congrArg (fun A : Mat₃ => fluxAct V A (F.value x)) (h x)).trans (fluxAct_one _)

theorem neg_mem_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Submodule ℝ E)
    (A : E →L[ℝ] E) {F G : E} (hG : G = 0) (h : A (G - F) ∈ T) : A F ∈ T := by
  subst hG
  rw [zero_sub, map_neg] at h
  exact (Submodule.neg_mem_iff _).mp h

theorem sub_mem_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Submodule ℝ E)
    (A : E →L[ℝ] E) (F : E) : A (F - F) ∈ T := by
  rw [sub_self, map_zero]
  exact T.zero_mem

section Smooth

variable {Q P Y : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The composition of bounded maps and products in the implicit equation. -/
def defectMap (R : P →L[ℝ] Y) (M : Q →L[ℝ] P →L[ℝ] P) (M' : P →L[ℝ] P) (T : Y →L[ℝ] P)
    (B : Y × P → P) (p : (Q × P) × Y) : Y := R (M' (M p.1.1 (T p.2 + B (p.2, p.1.2))))

theorem defectMap_contDiff (R : P →L[ℝ] Y) (M : Q →L[ℝ] P →L[ℝ] P) (M' : P →L[ℝ] P)
    (T : Y →L[ℝ] P) {B : Y × P → P} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (defectMap R M M' T B) := by
  have h₁ : ContDiff ℝ ∞ fun p : (Q × P) × Y => M p.1.1 :=
    M.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have h₂ : ContDiff ℝ ∞ fun p : (Q × P) × Y => T p.2 + B (p.2, p.1.2) :=
    (T.contDiff.comp contDiff_snd).add
      (hB.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
  exact R.contDiff.comp (M'.contDiff.comp (h₁.clm_apply h₂))

end Smooth

theorem fixed_arith {Y P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P]
    [NormedSpace ℝ P] (R : P →L[ℝ] Y) (T : Y →L[ℝ] P) (hT : ∀ v, R (T v) = v) (v : Y) (F : P) :
    R (T v + F) = v - -(R F) := by
  rw [map_add, hT, sub_neg_eq_add]

end Inverse

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K)

/-- The fixed points of the gauge map are the solutions of the weak equation. -/
theorem fixed_iff (Γ : SkewH) (φ : SkewX) :
    φ = S.gaugeMap Γ φ ↔ gaugeEquation S.coefficient Γ φ := by
  refine (S.gaugeMap_iff Γ φ).trans ((S.divergence_zero_iff _).trans ?_)
  exact iff_of_eq (congrArg (· ∈ (gradientClosure ℝ Skew₃)ᗮ)
    (S.fluxH_value (gaugedClass φ Γ)).symm)

theorem inverse_dX (v : SkewX) : S.inverse Skew₃ (dX Skew₃ v) = v :=
  (S.inverse_unique (F := dX Skew₃ v) (v := v)
    (sub_mem_zero (gradientClosure ℝ Skew₃)ᗮ (S.fluxL Skew₃) v.gradient)).symm

/-- The map `Ψ((q,Γ),v) = R_s(q_s⁻¹q(dv + B(v,Γ)))` on a fixed leaf. -/
def defect (q' : Cb 1 Mat₃) : (Cb 1 Mat₃ × SkewH) × SkewX → SkewX :=
  defectMap (Q := Cb 1 Mat₃) (P := SkewH) (Y := SkewX) (S.inverse Skew₃)
    (mulH (fluxAct Skew₃)) (mulH (fluxAct Skew₃) q') (dX Skew₃).toContinuousLinearMap
      fun p => skewFlux p.1 p.2

theorem defect_apply (q' q : Cb 1 Mat₃) (Γ : SkewH) (v : SkewX) :
    S.defect q' ((q, Γ), v) = S.inverse Skew₃ (mulH (fluxAct Skew₃) q'
      (mulH (fluxAct Skew₃) q (gaugedClass v Γ))) := rfl

theorem defect_smooth (q' : Cb 1 Mat₃) : ContDiff ℝ ∞ (S.defect q') :=
  defectMap_contDiff (Q := Cb 1 Mat₃) (P := SkewH) (Y := SkewX) (S.inverse Skew₃)
    (mulH (fluxAct Skew₃)) (mulH (fluxAct Skew₃) q') (dX Skew₃).toContinuousLinearMap
      skewFlux_smooth

variable {q' : Cb 1 Mat₃}

/-- At the coefficients of the leaf the map is the identity minus the gauge map. -/
theorem defect_coefficient (h : ∀ x, Cb.field q' x * Cb.field S.coefficient x = 1) (Γ : SkewH)
    (v : SkewX) : S.defect q' ((S.coefficient, Γ), v) = v - S.gaugeMap Γ v := by
  refine (S.defect_apply q' S.coefficient Γ v).trans ?_
  refine (congrArg (S.inverse Skew₃) (mulH_cancel h (gaugedClass v Γ))).trans ?_
  refine (fixed_arith (Y := SkewX) (P := SkewH) (S.inverse Skew₃)
    (dX Skew₃).toContinuousLinearMap S.inverse_dX v (skewFlux v Γ)).trans ?_
  exact congrArg (fun F : SkewH => v - -(S.inverse Skew₃ F)) (add_skewRemainder Γ v).symm

/-- The zeros of the map solve the weak equation. -/
theorem defect_zero (h : ∀ x, Cb.field S.coefficient x * Cb.field q' x = 1) {q : Cb 1 Mat₃}
    {Γ : SkewH} {v : SkewX} (h₀ : S.defect q' ((q, Γ), v) = 0) : gaugeEquation q Γ v := by
  have h₁ := S.inverse_spec (mulH (fluxAct Skew₃) q' (mulH (fluxAct Skew₃) q (gaugedClass v Γ)))
  have hg : (S.inverse Skew₃ (mulH (fluxAct Skew₃) q'
      (mulH (fluxAct Skew₃) q (gaugedClass v Γ)))).gradient = 0 :=
    (congrArg Elliptic.X.gradient ((S.defect_apply q' q Γ v).symm.trans h₀)).trans gradient_zero_X
  have h₂ := neg_mem_zero _ (S.fluxL Skew₃) hg h₁
  refine (congrArg (· ∈ (gradientClosure ℝ Skew₃)ᗮ) ?_).mpr h₂
  refine Eq.trans ?_ (S.fluxH_value _)
  exact congrArg H1.value (mulH_cancel h (mulH (fluxAct Skew₃) q (gaugedClass v Γ))).symm

end RegularLeaf
end Curvature.Coulomb
