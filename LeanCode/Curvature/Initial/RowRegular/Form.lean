import Curvature.Initial.RowRegular.Scalar

/-!
# Extended shape tensors and divided differences

The same fixed left centre is used on both sides. Spatial differentiation
acts on the ambient bilinear forms with both connection corrections.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowRegular
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open RowFields (symbol scalar form)
open Rows (Side Kind)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

theorem flip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space × Sphere → Space →L[ℝ] Space →L[ℝ] E}
    (h : ContMDiff I 𝓘(ℝ,Space →L[ℝ] Space →L[ℝ] E) ∞ f) :
    ContMDiff I 𝓘(ℝ,Space →L[ℝ] Space →L[ℝ] E) ∞ (fun z => (f z).flip) := by
  have hl : ContDiff ℝ ∞ (fun p : Space →L[ℝ] Space →L[ℝ] E => p.flip) := by
    refine contDiff_clm_apply_iff.mpr fun v => contDiff_clm_apply_iff.mpr fun w => ?_
    exact (contDiff_id.clm_apply (contDiff_const (c := w))).clm_apply (contDiff_const (c := v))
  exact hl.contMDiff.comp h

variable (P : Pair)

theorem metric_smooth :
    ContMDiff I 𝓘(ℝ,Chart.Form Space) ∞ (fun z : Space × Sphere => P.G.metric.dot z.1) := by
  have he : ContDiff ℝ ∞ P.G.metric.dot :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular P.metric_smooth.contDiffOn)
  exact he.contMDiff.comp contMDiff_fst

theorem projection :
    ContMDiff I 𝓘(ℝ,Space →L[ℝ] Space) ∞ (fun z : Space × Sphere =>
      (P.G.phase z.2).project z.1) := by
  have he : ContDiff ℝ ∞ (fun p : (Space →L[ℝ] ℝ) × Space => p.1.smulRight p.2) :=
    contDiff_fst.smulRight contDiff_snd
  exact (contMDiff_const (c := ContinuousLinearMap.id ℝ Space)).sub
    (he.contMDiff.comp (((metric_smooth P).clm_apply (normal_smooth P)).prodMk_space
      (normal_smooth P)))

theorem nabla_normal :
    ContMDiff I 𝓘(ℝ,Space →L[ℝ] Space) ∞ (fun z : Space × Sphere =>
      P.G.metric.nabla (P.G.N z.2) z.1) :=
  (partial_smooth (normal_smooth P)).add
    ((flip (connection_smooth P)).clm_apply (normal_smooth P))

theorem shape :
    ContMDiff I 𝓘(ℝ,Chart.Form Space) ∞ (fun z : Space × Sphere => P.G.theta z.2 z.1) :=
  flip ((flip ((metric_smooth P).clm_comp ((nabla_normal P).clm_comp
    (projection P)))).clm_comp (projection P))

variable (s : Side) (b : Bool)

theorem form_smooth :
    ContMDiff I 𝓘(ℝ,Chart.Form Space) ∞ (fun z : Space × Sphere => form P s b z.2 z.1) := by
  have hh : ContMDiff I 𝓘(ℝ,Chart.Form Space) ∞ (fun z : Space × Sphere =>
      P.G.theta P.pair.left.center z.1) :=
    (SelectedTheta.smooth (RowFields.regular P) P.pair.left.center).contMDiff.comp contMDiff_fst
  let L := P.d⁻¹ • ContinuousLinearMap.id ℝ (Chart.Form Space)
  have he : ContMDiff I 𝓘(ℝ,Chart.Form Space) ∞
      (fun z : Space × Sphere => P.d⁻¹ • (P.G.theta z.2 z.1 - P.G.theta P.pair.left.center z.1)) :=
    L.contDiff.contMDiff.comp ((shape P).sub hh)
  cases b with
  | false => exact shape P
  | true =>
    cases s with
    | left => exact he.neg
    | right => exact he

theorem form_spatial (w : Sphere) : ContDiff ℝ ∞ (form P s b w) := by
  have hh (z : Sphere) : ContDiff ℝ ∞ (P.G.theta z) := SelectedTheta.smooth (RowFields.regular P) z
  have he := ((hh w).sub (hh P.pair.left.center)).const_smul (P.d⁻¹)
  cases b with
  | false => exact hh w
  | true =>
    cases s with
    | left => exact he.neg
    | right => exact he

theorem form_exterior (w : Sphere) (x : Space) (hx : P.G.R₀ < ‖x‖) : form P s b w x = 0 := by
  cases b <;> cases s <;> simp [form,theta_exterior P _ x hx]

theorem formD_smooth (i j k : Fin 3) : ContMDiff I 𝓘(ℝ,ℝ) ∞
    (fun z : Space × Sphere =>
      Chart.formD P.G.metric.dot (form P s b z.2) z.1 (axis i) (axis j) (axis k)) := by
  have hd (w : Sphere) (x : Space) := (form_spatial P s b w).differentiable (by simp) x
  have hc (a : Fin 3) : ContMDiff I 𝓘(ℝ,Space) ∞ (fun _ : Space × Sphere => axis a) :=
    contMDiff_const
  have hf := form_smooth P s b
  have hΓ := (connection_smooth P).clm_apply (hc i)
  simp_rw [fun w x => Chart.formD_apply (hd w x) P.G.metric.dot (axis i) (axis j) (axis k)]
  exact ((((partial_smooth hf).clm_apply (hc i)).clm_apply (hc j)).clm_apply (hc k)).sub
    (((hf.clm_apply (hΓ.clm_apply (hc j))).clm_apply (hc k)).add
      ((hf.clm_apply (hc j)).clm_apply (hΓ.clm_apply (hc k))))

theorem formD_exterior (w : Sphere) (x : Space) (hx : P.G.R₀ < ‖x‖) (u v z : Space) :
    Chart.formD P.G.metric.dot (form P s b w) x u v z = 0 := by
  rw [Chart.formD_apply ((form_spatial P s b w).differentiable (by simp) x),
    exterior_derivative (form_exterior P s b w) x hx,form_exterior P s b w x hx]
  simp

end Curvature.Initial.RowRegular
