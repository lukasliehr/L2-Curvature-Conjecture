import Curvature.Optical.Buffer.Angular.HessianRate
import Curvature.Optical.Buffer.Increment
import Curvature.Optical.RayVariation.Mixed

/-!
# Label derivatives of the round Hessian along the rays

Step 2 of `st:fd115-1:normal-derivatives`, transport part. At fixed time the differential `D_yx` of
the inverse optical chart in the two angular labels maps onto the screen, with norm at most two in
both directions. Hence `|d_P𝓗_ab|` and the label derivative `Z` of `𝓗_ab(t,x(t,y))` bound each other
up to a factor two. The label derivative commutes with `∂_t` at interior times and is continuous up
to the caps, so `|Z(t)| ≤ |Z(0)|+2∫F` with `F = 4|𝔞|+8|∇b|+4(|∇W_a|+|∇W_b|)`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label)
open Parabolic (spatialDeriv)
open PhaseSlab (angularHess normalC)
open Slab (side)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The spatial differential of a function which is smooth up to the caps is continuous in time. -/
theorem spatial_continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : ℝ} (hS : 0 < S) {G : ℝ × E → F}
    (hG : ContDiffOn ℝ ∞ G (Icc 0 S ×ˢ univ)) (w : E) :
    ContinuousOn (fun s => spatialDeriv G (s,w)) (Icc 0 S) := by
  have hu : UniqueDiffOn ℝ (Icc (0:ℝ) S ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  have hm : MapsTo (fun s : ℝ => (s,w)) (Icc 0 S) (Icc 0 S ×ˢ univ) := fun s hs => ⟨hs,mem_univ _⟩
  have hc : ContinuousOn (fun s => fderivWithin ℝ G (Icc 0 S ×ˢ univ) (s,w)) (Icc 0 S) :=
    (hG.continuousOn_fderivWithin hu (by simp)).comp
      (continuous_id.prodMk continuous_const).continuousOn hm
  refine (hc.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr
    fun s hs => ?_
  have hd := ((hG (s,w) ⟨hs,mem_univ _⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact (hd.comp_hasFDerivAt w (hasFDerivAt_prodMk_right (𝕜 := ℝ) s w)
    (.of_forall fun x => ⟨hs,mem_univ x⟩)).fderiv

/-- The interval formula with extended norms. -/
theorem increment_enorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S t : ℝ} (ht : t ∈ Icc 0 S) {u v : ℝ → E} (hu : ContinuousOn u (Icc 0 S))
    (hv : ContinuousOn v (Icc 0 S)) (h : ∀ s ∈ Ioo 0 S, HasDerivAt u (v s) s) :
    ‖u t‖ₑ ≤ ‖u 0‖ₑ + ∫⁻ s in Icc 0 S, ‖v s‖ₑ := by
  have hm : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have h₆ := increment ht.1 (hu.mono hm) (hv.mono hm) fun s hs => h s ⟨hs.1,hs.2.trans_le ht.2⟩
  rw [sub_eq_iff_eq_add'] at h₆
  rw [h₆]
  refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [intervalIntegral.integral_of_le ht.1]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono_set (Ioc_subset_Icc_self.trans hm))

/-- If `∂_tH = R`, a label derivative of H changes by the integral of the label derivative of R. -/
theorem spatial_transport {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {S t : ℝ} (hS : 0 < S) (ht : t ∈ Icc 0 S) {H R : ℝ × E → F}
    (hH : ContDiffOn ℝ ∞ H (Icc 0 S ×ˢ univ)) (hR : ContDiffOn ℝ ∞ R (Icc 0 S ×ˢ univ))
    (h : ∀ s ∈ Icc 0 S, ∀ z, HasDerivWithinAt (fun r => H (r,z)) (R (s,z)) (Icc 0 S) s)
    (L : E' →L[ℝ] E) (w : E) : ‖(spatialDeriv H (t,w)).comp L‖ₑ ≤
      ‖(spatialDeriv H (0,w)).comp L‖ₑ + ∫⁻ s in Icc 0 S, ‖(spatialDeriv R (s,w)).comp L‖ₑ := by
  have h₂ (s : ℝ) (hs : s ∈ Ioo 0 S) :
      HasDerivAt (fun r => spatialDeriv H (r,w)) (spatialDeriv R (s,w)) s := by
    have hg : Slab.Germ (Icc 0 S) H (s,w) := ⟨Ioo 0 S ×ˢ univ,H,isOpen_Ioo.prod isOpen_univ,
      ⟨hs,mem_univ _⟩,hH.mono (prod_mono_left Ioo_subset_Icc_self),.rfl⟩
    have hs' := Ioo_subset_Icc_self hs
    exact (hg.deriv_spatial hs' (uniqueDiffOn_Icc hS s hs')
      (.of_forall fun z => h s hs' z)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  refine increment_enorm (E := E' →L[ℝ] F) ht
    (u := fun s => (spatialDeriv H (s,w)).comp L) (v := fun s => (spatialDeriv R (s,w)).comp L)
    ((spatial_continuous hS hH w).clm_comp continuousOn_const)
    ((spatial_continuous hS hR w).clm_comp continuousOn_const) fun s hs => ?_
  simpa using (h₂ s hs).clm_comp (hasDerivAt_const s L)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) {θ : Sphere} (a : AngularBasis θ)

/-- The derivative in the two angular labels of a slab function in the inverse optical chart. -/
def labelDeriv (F : ℝ × Space → ℝ) (p : ℝ × (ℝ × R₂)) : R₂ →L[ℝ] ℝ :=
  (spatialDeriv (fun q : ℝ × (ℝ × R₂) => F (q.1,B.chart a q)) p).comp (.inr ℝ ℝ R₂)

/-- The vector `D_yx[e]`. -/
def labelVector (p : ℝ × (ℝ × R₂)) (e : R₂) : Space := spatialDeriv (B.chart a) p (0,e)

namespace Charts

variable {B} (h : B.Charts 2) {t : ℝ} (ht : t ∈ Icc 0 S)
include h

theorem chart_pull {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ ∞ F (Icc 0 S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × R₂) => F (q.1,B.chart a q)) (Icc 0 S ×ˢ univ) :=
  hF.comp (contDiffOn_fst.prodMk (h.chart_smooth a).smooth) fun _ hz => ⟨hz.1,mem_univ _⟩

include ht

theorem labelDeriv_apply {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ ∞ F (Icc 0 S ×ˢ univ))
    (w : ℝ × R₂) (e : R₂) : B.labelDeriv a F (t,w) e =
      diff (Time.Domain.closedInterval B.pos) F (t,B.chart a (t,w))
        ((0:ℝ),B.labelVector a (t,w) e) := by
  have hc := (((h.chart_smooth a).spatial ht).differentiable (by simp) w).hasFDerivAt
  have hd := ((hF (t,B.chart a (t,w)) ⟨ht,mem_univ _⟩).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hm : ∀ᶠ z in 𝓝 w, (t,B.chart a (t,z)) ∈ Icc 0 S ×ˢ (univ : Set Space) :=
    .of_forall fun _ => ⟨ht,mem_univ _⟩
  exact DFunLike.congr_fun (hd.comp_hasFDerivAt w
    ((hasFDerivAt_prodMk_right (𝕜 := ℝ) t (B.chart a (t,w))).comp w hc) hm).fderiv ((0:ℝ),e)

/-- `|D_yx[e]| ≤ 2|e|`. -/
theorem labelVector_length (w : ℝ × R₂) (e : R₂) :
    B.slab.length (t,B.chart a (t,w)) (B.labelVector a (t,w) e) ≤ 2 * ‖e‖ :=
  (h.chart_speed ht a w (0,e)).trans_eq (congrArg (2 * ·) (norm_section a e))

/-- `D_yx[e]` is tangent to the section. -/
theorem labelVector_normal (w : ℝ × R₂) (e : R₂) :
    B.slab.slice (t,B.chart a (t,w)) (B.N (t,B.chart a (t,w)) θ) (B.labelVector a (t,w) e) =
      0 := by
  have h₃ : (fun w => B.u (t,B.chart a (t,w),θ)) = Prod.fst := funext fun w => h.u_chart a ht w
  have h₄ := h.chart_phase ht a θ w (0,e)
  rw [h₃,fderiv_fst] at h₄
  rw [B.normal_slice ht]
  refine neg_eq_zero.mpr (mul_eq_zero_of_right _ ?_)
  exact h₄.symm

/-- Every vector of the screen is `D_yx[e]` for a label vector of at most twice its length. -/
theorem exists_labelVector (w : ℝ × R₂) {V : Space}
    (hV : B.slab.slice (t,B.chart a (t,w)) (B.N (t,B.chart a (t,w)) θ) V = 0) :
    ∃ e : R₂, B.labelVector a (t,w) e = V ∧ ‖e‖ ≤ 2 * B.slab.length (t,B.chart a (t,w)) V := by
  set x := B.chart a (t,w) with hx
  set q : ℝ × R₂ := (label a).symm (fderiv ℝ (Ψ B.u t θ) x V) with hq
  have hl : label a q = fderiv ℝ (Ψ B.u t θ) x V := (label a).apply_symm_apply _
  have h₁ : spatialDeriv (B.chart a) (t,w) q = V := by
    have h₂ := h.inverse t ht θ x (spatialDeriv (B.chart a) (t,w) q - V)
    have h₅ : fderiv ℝ (Ψ B.u t θ) x (spatialDeriv (B.chart a) (t,w) q - V) =
        label a (ContinuousLinearMap.inr ℝ ℝ R₂ 0) := by
      rw [map_sub,h.label_deriv a ht,hl,sub_self,map_zero,map_zero]
    have h₃ : B.slab.length (t,x) (spatialDeriv (B.chart a) (t,w) q - V) = 0 :=
      le_antisymm (h₂.trans_eq (mul_eq_zero_of_right _ ((congrArg norm h₅).trans
        ((norm_section a 0).trans norm_zero)))) (length_nonneg _ _ _)
    have h₄ := B.norm_le_length ht x (spatialDeriv (B.chart a) (t,w) q - V)
    rw [h₃,mul_zero] at h₄
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h₄)
  have h₀ : q.1 = 0 := by
    have h₃ : (fun w => B.u (t,B.chart a (t,w),θ)) = Prod.fst := funext fun w => h.u_chart a ht w
    have h₄ := h.chart_phase ht a θ w q
    rw [h₃,fderiv_fst,h₁] at h₄
    rw [B.normal_slice ht,neg_eq_zero] at hV
    have hb : B.b (t,x) θ ≠ 0 := (B.phase.b_pos (p := (t,x)) ht (mem_univ θ)).ne'
    exact h₄.trans ((mul_eq_zero.mp hV).resolve_left hb)
  have h₂ : ((0:ℝ),q.2) = q := Prod.ext h₀.symm rfl
  refine ⟨q.2,?_,?_⟩
  · change spatialDeriv (B.chart a) (t,w) (0,q.2) = V
    rw [h₂,h₁]
  · have h₃ := norm_section a q.2
    change ‖label a (0,q.2)‖ = _ at h₃
    rw [← h₃,h₂,hl]
    exact h.forward t ht θ x V

section Hessian

variable {c d : planeAt θ} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (w : ℝ × R₂)
include hc hd

theorem labelHess_le : ‖B.labelDeriv a (angularHess B.phase θ c d) (t,w)‖ ≤
    4 * B.slab.length (t,B.chart a (t,w)) (normalC B.phase (t,B.chart a (t,w)) θ c d) +
      32 * ‖B.db (t,B.chart a (t,w)) θ‖ := by
  have h₀ := (B.db (t,B.chart a (t,w)) θ).opNorm_nonneg
  have h₁ := length_nonneg B.slab (t,B.chart a (t,w)) (normalC B.phase (t,B.chart a (t,w)) θ c d)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [h.labelDeriv_apply a ht (F := angularHess B.phase θ c d)
    (function_contDiff (PhaseSlab.smooth_hessian B.phase θ c d))]
  refine (B.hessian_upper (p := (t,B.chart a (t,w))) h ht hc hd
    (h.labelVector_normal a ht w e)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.labelVector_length a ht w e)
    (by positivity)).trans_eq ?_
  ring

theorem screen_le_labelHess :
    B.slab.length (t,B.chart a (t,w)) (normalC B.phase (t,B.chart a (t,w)) θ c d) ≤
      4 * ‖B.labelDeriv a (angularHess B.phase θ c d) (t,w)‖ +
        8 * ‖B.db (t,B.chart a (t,w)) θ‖ := by
  set p : ℝ × Space := (t,B.chart a (t,w)) with hp
  have hs : B.slab.slice p (B.N p θ) (normalC B.phase p θ c d) = 0 :=
    ((B.slab.riemannian t ht).symm _ _ _).trans (PhaseSlab.normalC_normal B.phase (p := p) ht c d)
  obtain ⟨e,he,hn⟩ := h.exists_labelVector a ht w hs
  refine (B.hessian_lower (p := p) (K := 2 * ‖B.labelDeriv a (angularHess B.phase θ c d) (t,w)‖)
    h ht hc hd (by positivity) ?_).trans_eq (by ring)
  have h₁ := h.labelDeriv_apply a ht
    (function_contDiff (PhaseSlab.smooth_hessian B.phase θ c d)) w e
  rw [he] at h₁
  refine (congrArg abs h₁.symm).trans_le (((B.labelDeriv a
    (angularHess B.phase θ c d) (t,w)).le_opNorm e).trans ?_)
  refine (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq ?_
  ring

end Hessian

/-- The label derivative of the round Hessian changes along the rays by the label derivative of its
rate. -/
theorem labelHess_transport {c d : planeAt θ}
    (hr : ContDiffOn ℝ ∞ (B.gramRate θ c d) (Icc 0 S ×ˢ univ)) (w : ℝ × R₂) :
    ‖B.labelDeriv a (angularHess B.phase θ c d) (t,w)‖ₑ ≤
      ‖B.labelDeriv a (angularHess B.phase θ c d) (0,w)‖ₑ +
        ∫⁻ s in Icc 0 S, ‖B.labelDeriv a (B.gramRate θ c d) (s,w)‖ₑ := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  refine spatial_transport B.pos ht
    (H := fun q : ℝ × (ℝ × R₂) => angularHess B.phase θ c d (q.1,B.chart a q))
    (R := fun q : ℝ × (ℝ × R₂) => B.gramRate θ c d (q.1,B.chart a q))
    (h.chart_pull a (function_contDiff (PhaseSlab.smooth_hessian B.phase θ c d)))
    (h.chart_pull a hr) (fun s hs z => ?_) (.inr ℝ ℝ R₂) w
  set y := label a z
  have k₁ := (h.rays θ (B.u (0,B.X θ (0,y),θ))).hasDeriv hs (x := B.X θ (0,y)) rfl
    (PhaseSlab.smooth_hessian B.phase θ c d)
  have hf (r) : (h.rays θ (B.u (0,B.X θ (0,y),θ))).flow (r,B.X θ (0,y)) = B.X θ (r,y) := by
    change B.X θ (r,Ψ B.u 0 θ (B.X θ (0,y))) = _
    rw [h.right θ h0]
  simp only [hf] at k₁
  refine k₁.congr_deriv (congrArg _ ?_)
  exact PhaseSlab.outgoing_hess B.phase (p := (s,B.X θ (s,y))) hs c d

end Charts
end BufferSlab

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ)

/-- `4|𝔞|+8|∇b|+4(|∇W_a|+|∇W_b|)`. -/
def rateLength (a c : planeAt F.face.θ) (q : ℝ × Space) : ℝ :=
  4 * ordinaryLength F.B.phase F.face.θ .acc q + 8 * ordinaryLength F.B.phase F.face.θ .gradb q +
    4 * (F.face.slopeA F.B a q + F.face.slopeA F.B c q)

/-- The length `|C_ab|` of an entry of `C = Π∇^σW`. -/
def screenEntry (a c : planeAt F.face.θ) (q : ℝ × Space) : ℝ :=
  F.B.slab.length q (normalC F.B.phase q F.face.θ a c)

variable {a c : planeAt F.face.θ} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
include ha hc

theorem labelRate_le {t : ℝ} (ht : t ∈ Icc 0 F.S) (y : R₂) :
    ‖F.B.labelDeriv F.face.a (F.B.gramRate F.face.θ a c) (t,(F.face.v,y))‖ ≤
      2 * F.rateLength a c (F.face.chart F.B (t,y)) := by
  have h₀ : 0 ≤ F.rateLength a c (F.face.chart F.B (t,y)) := by
    have h₁ := ordinaryLength_nonneg F.B.phase F.face.θ .acc (F.face.chart F.B (t,y))
    have h₂ := ordinaryLength_nonneg F.B.phase F.face.θ .gradb (F.face.chart F.B (t,y))
    have h₃ : 0 ≤ F.face.slopeA F.B a (F.face.chart F.B (t,y)) := sliceLength_nonneg _
    have h₄ : 0 ≤ F.face.slopeA F.B c (F.face.chart F.B (t,y)) := sliceLength_nonneg _
    rw [rateLength]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [F.charts.labelDeriv_apply F.face.a ht
    (F.B.gramRate_contDiff (F.column_smooth a ha) (F.column_smooth c hc))]
  refine (F.gramRate_le F.charts ha hc (p := F.face.chart F.B (t,y)) ht _).trans ?_
  refine (mul_le_mul_of_nonneg_left (F.charts.labelVector_length F.face.a ht (F.face.v,y) e)
    h₀).trans_eq ?_
  ring

/-- `|C_ab|(t) ≤ 16|C_ab|(0)+128|p|(0)+8|p|(t)+8∫F` on every ray of the face. -/
theorem screenEntry_transport {t : ℝ} (ht : t ∈ Icc 0 F.S) (y : R₂) :
    ENNReal.ofReal (F.screenEntry a c (F.face.chart F.B (t,y))) ≤
      16 * ENNReal.ofReal (F.screenEntry a c (F.face.chart F.B (0,y))) +
        ENNReal.ofReal (128 * ‖F.B.db (F.face.chart F.B (0,y)) F.face.θ‖ +
          8 * ‖F.B.db (F.face.chart F.B (t,y)) F.face.θ‖) +
        8 * ∫⁻ s in Icc 0 F.S, ENNReal.ofReal (F.rateLength a c (F.face.chart F.B (s,y))) := by
  have h0 : (0:ℝ) ∈ Icc 0 F.S := left_mem_Icc.mpr F.B.pos.le
  let Z (s : ℝ) := F.B.labelDeriv F.face.a (angularHess F.B.phase F.face.θ a c) (s,(F.face.v,y))
  have h₁ : F.screenEntry a c (F.face.chart F.B (t,y)) ≤
      4 * ‖Z t‖ + 8 * ‖F.B.db (F.face.chart F.B (t,y)) F.face.θ‖ :=
    F.charts.screen_le_labelHess F.face.a ht ha hc (F.face.v,y)
  have h₂ : ‖Z 0‖ ≤ 4 * F.screenEntry a c (F.face.chart F.B (0,y)) +
      32 * ‖F.B.db (F.face.chart F.B (0,y)) F.face.θ‖ :=
    F.charts.labelHess_le F.face.a h0 ha hc (F.face.v,y)
  have h₃ : ‖Z t‖ₑ ≤ ‖Z 0‖ₑ + 2 * ∫⁻ s in Icc 0 F.S,
      ENNReal.ofReal (F.rateLength a c (F.face.chart F.B (s,y))) := by
    refine (F.charts.labelHess_transport F.face.a ht
      (F.B.gramRate_contDiff (F.column_smooth a ha) (F.column_smooth c hc)) (F.face.v,y)).trans
        (add_le_add le_rfl ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (F.labelRate_le ha hc hs y)).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  set I := ∫⁻ s in Icc 0 F.S, ENNReal.ofReal (F.rateLength a c (F.face.chart F.B (s,y)))
  set e := F.screenEntry a c (F.face.chart F.B (0,y)) with he
  set p₀ := ‖F.B.db (F.face.chart F.B (0,y)) F.face.θ‖ with hp₀
  set p₁ := ‖F.B.db (F.face.chart F.B (t,y)) F.face.θ‖ with hp₁
  have k₀ : 0 ≤ e := length_nonneg _ _ _
  have k₁ : 0 ≤ p₀ := ContinuousLinearMap.opNorm_nonneg _
  have k₂ : 0 ≤ p₁ := ContinuousLinearMap.opNorm_nonneg _
  have h₄ : ‖Z 0‖ₑ ≤ ENNReal.ofReal (4 * e + 32 * p₀) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h₂
  calc _ ≤ 4 * ‖Z t‖ₑ + ENNReal.ofReal (8 * p₁) := by
        refine (ENNReal.ofReal_le_ofReal h₁).trans_eq ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat,ofReal_norm]
    _ ≤ 4 * (ENNReal.ofReal (4 * e + 32 * p₀) + 2 * I) + ENNReal.ofReal (8 * p₁) := by
        gcongr
        exact h₃.trans (add_le_add h₄ le_rfl)
    _ = _ := by
        have e₁ : ENNReal.ofReal (4 * e + 32 * p₀) =
            4 * ENNReal.ofReal e + 32 * ENNReal.ofReal p₀ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
        have e₂ : ENNReal.ofReal (128 * p₀ + 8 * p₁) =
            128 * ENNReal.ofReal p₀ + 8 * ENNReal.ofReal p₁ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
        have e₃ : ENNReal.ofReal (8 * p₁) = 8 * ENNReal.ofReal p₁ := by
          rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
        rw [e₁,e₂,e₃]
        ring

end SignedFace
end Curvature.Optical.Buffer
