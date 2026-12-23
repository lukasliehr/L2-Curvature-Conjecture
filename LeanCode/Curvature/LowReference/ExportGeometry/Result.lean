import Curvature.LowReference.ExportGeometry.PhaseBounds
import Curvature.LowReference.ExportGeometry.SecondDerivative
import Curvature.LowReference.NormalLabels.Result

/-!
# Orientation, flux and low tensors

Lemma `st:fd180-6:geometry`. For a provisional product of length one at the numbers of
`st:fd180-5:choices` with `max(η,β) ≤ δ_pre` the exported slab with the clock `q t_f` obeys (R1),
(R2) and (R3) at `(C_ph,η)`, the comparison two in the labels, `1/2 ≤ n ≤ 1` and the bound of the
Hessian of the lapse and of the Ricci tensor on every fibre. All norms are carried to the normal
record `N`, where (B1) bounds the curvature and the fluxes by `m`, the exterior constant bounds the
second form and the lapse by `C_L m`, and the angular estimates bound the phases by `128C_ray η`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord.PrefixParameters.Admissible

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Harmonic (X volumeMeasure)
open Initial.Annulus (Parameters)
open LowReference.Export (domain_iff)
open LowReference.Selected (SignedDatum factor_square)
open Optical.Lapse (slab)
open Optical.Lapse.Framed (sliceSup)
open Optical.NormalData (minus plus)
open Registration.UnitTime (domain sign)
open Strategy (Sign)

universe u

/-- Two terms with the same bound. -/
private theorem two_terms {x y : ℝ≥0∞} {a b : ℝ} (hx : x ≤ ENNReal.ofReal a)
    (hy : y ≤ ENNReal.ofReal a) (h : 2 * a ≤ b) : x + y ≤ ENNReal.ofReal b := by
  refine (add_le_add hx hy).trans ?_
  rw [← two_mul,← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal h

/-- A length on a leaf is at most its supremum. -/
private theorem le_sliceSup {a t : ℝ} (F : ∀ t, t ∈ Icc 0 a → X → ℝ) (ht : t ∈ Icc 0 a) (x : X) :
    ENNReal.ofReal (F t ht x) ≤ sliceSup F t :=
  le_iSup₂ (f := fun (ht : t ∈ Icc 0 a) (x : X) => ENNReal.ofReal (F t ht x)) ht x

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {V : PrefixParameters p} {h : V.Admissible.{u}} {η₀ : ℝ} {hη : η₀ ∈ Ioc (0:ℝ) 1}
    {Y : SignedDatum A (h.signedNumbers hη)} {hY : Y.Prepared V.common.cap.input}
    (hδ : max Y.η Y.β ≤ V.δpre) (R : Y.ProvisionalProduct.{u} hY 1) (b : Bool)
include hδ

/-- The sizes: `2m ≤ C_ph η`, `2C_L m ≤ C_ph η` and `128C_ray η ≤ min(1/2,C_ph η)`. -/
theorem export_sizes : 2 * (h.normalRecord hδ R).q.m ≤ V.Cph * Y.η ∧
    2 * (V.low.exterior.C * (h.normalRecord hδ R).q.m) ≤ V.Cph * Y.η ∧
    128 * V.common.Cray * (h.normalRecord hδ R).q.η ≤ 1/2 ∧
    128 * V.common.Cray * (h.normalRecord hδ R).q.η ≤ V.Cph * Y.η ∧
    max (h.normalRecord hδ R).q.η (h.normalRecord hδ R).q.β ≤ V.δpre := by
  obtain ⟨-,-,h₁,h₂,h₃⟩ := (h.normal_geometry hδ R).sizes
  have hN : max (h.normalRecord hδ R).q.η (h.normalRecord hδ R).q.β ≤ V.δpre := by rwa [h₂,h₃]
  have h₄ : (h.normalRecord hδ R).q.m ≤ Y.η := h₁.trans_le (h.datum_sizes hδ).1.2.2.2
  have h₅ : 0 ≤ (h.normalRecord hδ R).q.m := (h.normalRecord hδ R).q.m_pos.le
  have h₆ : 0 ≤ V.Cph := zero_le_two.trans V.two_le_Cph
  refine ⟨?_,?_,(h.ray_le (h.normalRecord hδ R) hN).trans (by norm_num),?_,hN⟩
  · exact mul_le_mul V.two_le_Cph h₄ h₅ h₆
  · rw [← mul_assoc]
    exact mul_le_mul V.exterior_le_Cph h₄ h₅ h₆
  · rw [h₂]
    exact mul_le_mul_of_nonneg_right V.ray_le_Cph Y.range.1.le

/-- `‖R(τ)‖₂ ≤ m` on every fibre and through every full face. -/
theorem export_curvature : (⨆ s, (R.product.exported b).curvatureSize s) +
    (⨆ i, (R.product.exportedPhases b i).flux) ≤ ENNReal.ofReal (V.Cph * Y.η) := by
  have hp (σ : Sign) : (R.product.exportedPhase b σ).flux ≤
      ENNReal.ofReal (h.normalRecord hδ R).q.m := iSup₂_le fun θ v => by
    have hv : v = sign b * σ.val * (sign b * σ.val * v) := by
      rw [← mul_assoc,factor_square,one_mul]
    rw [hv]
    refine (R.product.exported_flux b σ θ (sign b * σ.val * v)).trans_le ?_
    have H := (h.normalRecord hδ R).datum.face_curvature σ θ (sign b * σ.val * v)
    exact H.1.trans_le H.2
  refine two_terms (iSup_le fun s => ?_) (iSup_le fun i => ?_) (h.export_sizes hδ R).1
  · rw [R.product.exported_curvatureSize b s]
    exact (h.normalRecord hδ R).datum.leaf_curvature ((domain_iff b s.val).mp s.property)
  · refine Fin.cases (hp plus) (fun j => ?_) i
    rw [Subsingleton.elim j 0]
    exact hp minus

/-- `‖k(τ)‖_{H¹}` and `‖𝐃k(τ)‖₂` are at most `C_L m`. -/
theorem export_second : (⨆ s, (R.product.exported b).kH1 s) +
    (⨆ s, (R.product.exported b).dkSize s) ≤ ENNReal.ofReal (V.Cph * Y.η) := by
  have H := (h.normal_geometry hδ R).outputs
  refine two_terms (iSup_le fun s => ?_) (iSup_le fun s => ?_) (h.export_sizes hδ R).2.1
  · have hs := R.product.exported_match b R.product.label_prefix s
    rw [hs.second_size]
    exact (le_add_left le_rfl).trans (H.leaf hs.time)
  · have hs : sign b * s.val ∈ Icc (0:ℝ) 1 := (domain_iff b s.val).mp s.property
    rw [R.product.exported_dkSize b s]
    exact (Optical.Lapse.Framed.critical_parts _ (H.slice _ hs)).ambient

/-- `|n-1| ≤ C_L m`. -/
theorem export_deviation (q : (R.product.exported b).M) : ‖(R.product.exported b).n q - 1‖ₑ ≤
    ENNReal.ofReal (V.low.exterior.C * (h.normalRecord hδ R).q.m) := by
  have H := (h.normal_geometry hδ R).outputs
  obtain ⟨s,x,rfl⟩ := R.product.exists_label b q
  have hs := R.product.exported_match b R.product.label_prefix s
  rw [hs.lapse,Real.enorm_eq_ofReal_abs]
  exact (le_sliceSup (h.normalRecord hδ R).datum.framed.defectLength hs.time x).trans
    (Optical.Lapse.Framed.critical_parts _ (H.slice _ hs.time)).defect

/-- `|∇n| ≤ C_L m` on every fibre. -/
theorem export_slope (s : (R.product.exported b).J) (q : (R.product.exported b).Slice s) :
    ENNReal.ofReal (((R.product.exported b).slab.level s).spatial.tensorNorm
      ((Tensor.oneFormEquiv _).symm (mvfderiv 𝓘(ℝ,X)
        ((R.product.exported b).n ∘ (R.product.exported b).j s) q).toLinearMap)) ≤
      ENNReal.ofReal (V.low.exterior.C * (h.normalRecord hδ R).q.m) := by
  have H := (h.normal_geometry hδ R).outputs
  obtain ⟨x,rfl⟩ := ((R.product.exported b).label s).surjective q
  have hs := R.product.exported_match b R.product.label_prefix s
  refine (congrArg ENNReal.ofReal (hs.gradient x)).trans_le ?_
  exact (le_sliceSup ((h.normalRecord hδ R).datum.framed.gradientLength
    (h.normalRecord hδ R).datum.framed.n) hs.time x).trans
      (Optical.Lapse.Framed.critical_parts _ (H.slice _ hs.time)).gradient_sup

/-- `|n-1|` and `|∇n|` are at most `C_L m`. -/
theorem export_lapse : (R.product.exported b).lapseError + (R.product.exported b).lapseGradient ≤
    ENNReal.ofReal (V.Cph * Y.η) :=
  two_terms (iSup_le (h.export_deviation hδ R b)) (iSup₂_le (h.export_slope hδ R b))
    (h.export_sizes hδ R).2.1

/-- `‖∇²n(τ)‖₂` and `‖Ric(τ)‖₂` are at most `C_L m` on every fibre. -/
theorem export_leaf (s : (R.product.exported b).J) :
    (R.product.exported b).lapseHessian s + (R.product.exported b).ricciSize s ≤
      ENNReal.ofReal (V.Cph * Y.η) := by
  have H := (h.normal_geometry hδ R).outputs
  have hs := R.product.exported_match b R.product.label_prefix s
  refine two_terms ?_ ?_ (h.export_sizes hδ R).2.1
  · rw [hs.hessian]
    exact (Optical.Lapse.Framed.critical_parts _ (H.slice _ hs.time)).hessian_two
  · rw [hs.ricci]
    exact (le_add_right le_rfl).trans (H.leaf hs.time)

/-- (R3) for both phases. -/
theorem export_phase (i : Fin 2) : (R.product.exportedPhases b i).Bounds V.Cph Y.η := by
  obtain ⟨-,-,h₁,h₂,hN⟩ := h.export_sizes hδ R
  have hp (σ : Sign) : (R.product.exportedPhase b σ).Bounds V.Cph Y.η :=
    R.product.exportedPhase_bounds b σ (Q := (h.normalRecord hδ R).phases)
      (h.label_conclusions (h.normalRecord hδ R) hN).phases V.two_le_Cph h₁ h₂
      (fun θ t ht => by
        obtain ⟨e,he,-,hm⟩ := h.slice_chart (h.normalRecord hδ R) hN σ θ ht
        exact ⟨e,he,hm⟩)
      fun z hz θ => h.angular_defect (h.normalRecord hδ R) hN σ hz θ
  refine Fin.cases (hp plus) (fun j => ?_) i
  rw [Subsingleton.elim j 0]
  exact hp minus

/-- `½I ≤ γ_τ ≤ 2I` in the labels. -/
theorem export_comparable : (R.product.exported b).Comparable 2 := fun s x v => by
  have hs := R.product.exported_match b R.product.label_prefix s
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (h.normal_geometry hδ R).metric _ hs.time x v
  rw [hs.metric,← one_div]
  exact ⟨h₁.trans h₂,h₃.trans h₄⟩

/-- `1/2 ≤ n ≤ 1`. -/
theorem export_range (q : (R.product.exported b).M) :
    (R.product.exported b).n q ∈ Icc (1/2:ℝ) 1 := by
  obtain ⟨s,x,rfl⟩ := R.product.exists_label b q
  have hs := R.product.exported_match b R.product.label_prefix s
  rw [hs.lapse]
  exact (h.normal_geometry hδ R).outputs.lapse _ ⟨hs.time,mem_univ x⟩

/-- **Lemma** `st:fd180-6:geometry`. With the constant `C_ph = max(2,128C_ray,2C_L)`, which depends
only on the choices of `st:fd180-5:choices`, every provisional product of length one with
`max(η,β) ≤ δ_pre` has all the asserted properties, for the export with either sign of the
clock. -/
theorem exported_geometry : ExportGeometry R b where
  bounds :=
    { constant := V.two_le_Cph
      size := ⟨Y.range.1,Y.range.2.trans hη.2⟩
      curvature := h.export_curvature hδ R b
      second := h.export_second hδ R b
      lapse := h.export_lapse hδ R b
      phase := h.export_phase hδ R b
      comparable := h.export_comparable hδ R b
      lapse_range := h.export_range hδ R b
      leaf := h.export_leaf hδ R b }
  cap := (export_labels R b).1
  product := (export_labels R b).2.1
  inverse := (export_labels R b).2.2
  generator := R.product.exported_generator b
  faces := R.product.exported_face b

end Curvature.NormalRecord.PrefixParameters.Admissible
