import Curvature.Initial.Antipodal.Directional
import Curvature.Initial.Antipodal.Symmetry

/-!
# Spectral separation for the plus operator

The common threshold cancels by symmetry. A strictly positive spectral
gap on each of the two sets then controls their full Gram pairing.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace ContDiff ComplexConjugate
noncomputable section

namespace Curvature.Initial.Antipodal
open Angular (Sphere Space)
open ScalarAssembly
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)
open FIO
open Bounds (D)

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {ha : A1 u R₀}
    {U H ε : ℝ} {W V : Window}

theorem Window.multiplier (W : Window) {e : Space} (he : ‖e‖ = 1) (t : ℝ) {δ : ℝ}
    (hd : 0 < δ) (hp : ∀ ξ ∈ W.E, δ ≤ ⟪e,ξ⟫_ℝ - t) :
    ∃ r : Gap.Multiplier volume δ (W.R + |t| + δ),
      ∀ v : W.X, ⇑(r.compress W.E v).val =ᵐ[volume]
        fun ξ => ((⟪e,ξ⟫_ℝ - t : ℝ) : ℂ) * v.val ξ := by
  have hr := W.positive
  have hu : δ ≤ W.R + |t| + δ := by linarith [abs_nonneg t]
  have hm : Measurable (fun ξ => ⟪e,ξ⟫_ℝ - t) :=
    ((continuous_const.inner continuous_id).sub continuous_const).measurable
  have hq : ∀ᵐ ξ ∂volume, ξ ∈ W.E → ⟪e,ξ⟫_ℝ - t ∈ Icc δ (W.R + |t| + δ) := by
    refine .of_forall fun ξ hx => ⟨hp ξ hx,?_⟩
    have hc := (abs_le.mp (abs_real_inner_le_norm e ξ)).2
    rw [he,one_mul] at hc
    linarith [W.bound ξ hx,neg_le_abs t]
  exact ⟨Gap.Multiplier.localize hd hu W.measurable hm hq,
    Gap.Multiplier.localize_ae hd hu W.measurable hm hq⟩

namespace Estimate
variable (h : Estimate a ha U H ε W) (k : Estimate a ha U H ε V)

def gram : Gap.Form W.X V.X := ((innerSLFlip ℂ (E := Scalar)).comp h.op).flip.comp k.op |>.flip

theorem gram_eq (v : W.X) (w : V.X) :
    h.gram k v w = pair (a.M plus (W.input v)) (a.M plus (V.input w)) :=
  (pair_eq (h.control v).mem (k.control w).mem).symm

theorem shifted {e : Space} (he : ‖e‖ = 1) (t : ℝ) (v : W.X) (w : V.X)
    {v' : W.X} {w' : V.X}
    (hv' : ⇑v'.val =ᵐ[volume] fun ξ => ((⟪e,ξ⟫_ℝ - t : ℝ) : ℂ) * v.val ξ)
    (hw' : ⇑w'.val =ᵐ[volume] fun ξ => ((⟪-e,ξ⟫_ℝ - -t : ℝ) : ℂ) * w.val ξ) :
    ‖h.gram k v' w + h.gram k v w'‖ ≤ 3 * (W.R + V.R) * U * H * ε * ‖v‖ * ‖w‖ := by
  have hh := symmetry e ((M_smooth a _).differentiable (by simp))
    ((M_smooth a _).differentiable (by simp)) (h.op_ae v) (k.op_ae w)
    (h.directional e t v hv') (k.directional (-e) (-t) w hw')
  simp only [inner_add_right,inner_add_left,inner_smul_right,inner_smul_left,
    Complex.ofReal_neg,map_neg,Complex.conj_ofReal] at hh
  have heq : h.gram k v' w + h.gram k v w' =
      -(⟪k.op w,h.remainder e v⟫_ℂ + ⟪k.remainder (-e) w,h.op v⟫_ℂ) := by
    change ⟪k.op w,h.op v'⟫_ℂ + ⟪k.op w',h.op v⟫_ℂ = _
    linear_combination hh
  rw [heq,norm_neg]
  refine (norm_add_le ..).trans ((add_le_add ((norm_inner_le_norm ..).trans
    (mul_le_mul (k.op_norm w) (h.remainder_norm he v) (norm_nonneg _)
      (mul_nonneg h.main_nonneg (norm_nonneg _)))) ((norm_inner_le_norm ..).trans
    (mul_le_mul (k.remainder_norm ((norm_neg e).trans he) w) (h.op_norm v)
      (norm_nonneg _) ((norm_nonneg _).trans (k.remainder_norm ((norm_neg e).trans he) w))))).trans_eq ?_)
  ring

include h k in
theorem gap {e : Space} (he : ‖e‖ = 1) (t : ℝ) {δ₁ δ₂ : ℝ}
    (hd : 0 < δ₁) (hd' : 0 < δ₂)
    (hp : ∀ ξ ∈ W.E, δ₁ ≤ ⟪e,ξ⟫_ℝ - t)
    (hq : ∀ ξ ∈ V.E, δ₂ ≤ t - ⟪e,ξ⟫_ℝ)
    {v w : D} (hv : v.val ∈ W.X) (hw : w.val ∈ V.X) :
    ‖pair (a.M plus v) (a.M plus w)‖ ≤
      3 * (W.R + V.R) * U * H * ε * ‖v.val‖ * ‖w.val‖ / (δ₁ + δ₂) := by
  obtain ⟨r,hr⟩ := W.multiplier he t hd hp
  obtain ⟨s,hs⟩ := V.multiplier ((norm_neg e).trans he) (-t) hd' (by
    intro ξ hx
    rw [inner_neg_left,neg_sub_neg]
    exact hq ξ hx)
  have hc : 0 ≤ 3 * (W.R + V.R) * U * H * ε := by
    rw [mul_assoc _ H]
    have := h.main_nonneg
    have := h.error_nonneg
    have := W.positive
    have := V.positive
    positivity
  have hgr := Gap.first_supported (E := W.E) (F := V.E) (H := h.gram k) r s hc
    (fun x y => h.shifted k he t x y (hr x) (hs y)) ⟨v.val,hv⟩ ⟨w.val,hw⟩
  rw [gram_eq] at hgr
  exact hgr

end Estimate
end Curvature.Initial.Antipodal
