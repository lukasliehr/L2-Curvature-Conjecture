import Curvature.Strategy.Provisional.AngularCharts.Tests
import Curvature.Strategy.Provisional.Labels

/-!
# Transported angular charts from the ray theorem

For `st:fd152-2:angular-charts`. The conclusions of the quantitative ray theorem on the normal
product of a prefix are stated in the fields of the transported datum. The inverse slice maps in the
labels of a round basis are the transported chart of the angular labels, and for `128r ≤ 1/2` it has
comparison two. The same smallness gives the comparison two for `b`, `d_ωb` and the Gram form.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.NormalData (Event Sign plus minus Ψ)
open Optical.NormalizedPhase (AngularBasis Charts Conclusions join join_norm label roundLabel
  roundLabel_eq scaled)
open Parabolic (spatialDeriv)

variable {S Λ r : ℝ} {T : TransportedDatum S} (h : UniformDatum T Λ) {σ : Sign}

namespace UniformDatum

/-- The metric of the slices in the angular labels `A_t = (v_σ,d_ωv_σ)(t,·,ω)` differs from the
round metric `e_ω` of `ℝ × T*_ω𝕊²` by at most `128r` in operator norm. -/
theorem label_metric (H : Charts h.product (scaled σ (T.u σ)) r) (θ : Sphere) {t : ℝ}
    (ht : t ∈ Icc 0 S) : ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
      ⇑e = Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) t θ ∧
      ∀ y Y Z, |T.slab.slice (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Z) -
        roundLabel Y Z| ≤ 128 * r * ‖Y‖ * ‖Z‖ := by
  obtain ⟨e,he,-,-,hg⟩ := H.slices θ t ht
  refine ⟨e,he,fun y Y Z => ?_⟩
  rw [← h.product_slice]
  exact hg y Y Z

/-- The three pointwise terms in the fields of the datum. -/
theorem label_pointwise (H : Charts h.product (scaled σ (T.u σ)) r) {p : Event}
    (hp : p.1 ∈ Icc 0 S) (θ : Sphere) : |T.b σ p θ - 1| + ‖angularD (T.b σ p) θ‖ +
      ‖angularGram T σ p θ - innerSL ℝ‖ ≤ 128 * r := by
  have hb : h.product.b (scaled σ (T.u σ)) p = T.b σ p := funext fun ν => h.product_b hp ν
  have hV : h.product.V (scaled σ (T.u σ)) p = T.V σ p := funext fun ν => h.product_V hp ν
  have hG : h.product.gramDefect (scaled σ (T.u σ)) p θ = ‖angularGram T σ p θ - innerSL ℝ‖ := by
    rw [NormalizedPhase.Product.gramDefect,NormalizedPhase.Product.G,NormalizedPhase.Product.W,hV,
      product_slice]
    rfl
  have he := H.pointwise p ⟨hp,mem_univ _⟩ θ
  rwa [hb,hG] at he

/-- The bounds with constant two for the null lapse, its angular differential and the Gram form. -/
theorem angular_comparison (H : Charts h.product (scaled σ (T.u σ)) r) (hr : 128 * r ≤ 1/2) :
    AngularComparison T σ 2 := by
  have h₂ (p : Event) (θ : Sphere) :=
    ContinuousLinearMap.opNorm_nonneg (angularGram T σ p θ - innerSL ℝ)
  have h₁ (p : Event) (θ : Sphere) := ContinuousLinearMap.opNorm_nonneg (angularD (T.b σ p) θ)
  refine ⟨one_le_two,fun p hp θ => ?_,fun p hp θ => ?_,fun p hp θ ζ => ?_⟩
  · have hb : |T.b σ p θ - 1| ≤ 1/2 := by linarith [h.label_pointwise H hp θ,h₁ p θ,h₂ p θ]
    rw [abs_le] at hb
    constructor <;> linarith [hb.1,hb.2]
  · linarith [h.label_pointwise H hp θ,h₂ p θ,abs_nonneg (T.b σ p θ - 1)]
  · have hG : ‖angularGram T σ p θ - innerSL ℝ‖ ≤ 1/2 := by
      linarith [h.label_pointwise H hp θ,h₁ p θ,abs_nonneg (T.b σ p θ - 1)]
    have he : |angularGram T σ p θ ζ ζ - ‖ζ‖^2| ≤ 1/2 * ‖ζ‖^2 := by
      have hq := ((angularGram T σ p θ - innerSL ℝ).le_opNorm₂ ζ ζ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG (norm_nonneg ζ))
          (norm_nonneg ζ))
      rw [Real.norm_eq_abs,_root_.sub_apply,_root_.sub_apply,innerSL_apply_apply,
        real_inner_self_eq_norm_sq] at hq
      linarith [hq]
    rw [abs_le] at he
    constructor <;> linarith [he.1,he.2,sq_nonneg ‖ζ‖]

/-- In the labels of a round basis the pull-back `g_a` of the slice metric by a chart with the
angular labels satisfies `‖g_a - I₃‖ ≤ 128r` in operator norm. -/
theorem label_near (H : Charts h.product (scaled σ (T.u σ)) r) {θ : Sphere} {a : AngularBasis θ}
    {C : FaceChart T σ θ} (hC : ∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = angularLabels T σ a (t,x))
    {t : ℝ} (ht : t ∈ Icc 0 S) (q v w : FaceLabels) :
    |C.metric (t,q) v w - (v.1*w.1 + ⟪v.2,w.2⟫)| ≤ 128 * r * (‖join v‖ * ‖join w‖) := by
  obtain ⟨f,hf,hg⟩ := h.label_metric H θ ht
  have hX : (fun q => C.X (t,q)) = fun q => f.symm (label a q) := by
    funext y
    have hy : C.inverse (t,f.symm (label a y)) = y := by
      rw [hC t ht,angularLabels]
      change (label a).symm (Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) t θ (f.symm (label a y))) = y
      rw [← hf,f.apply_symm_apply,(label a).symm_apply_apply]
    have hx := C.slices.left t ht (f.symm (label a y))
    rwa [hy] at hx
  have hd (w : FaceLabels) :
      spatialDeriv C.X (t,q) w = fderiv ℝ f.symm (label a q) (label a w) := by
    have h₁ : HasFDerivAt f.symm (fderiv ℝ f.symm (label a q)) (label a q) :=
      (f.symm.contDiff.differentiable (by simp) _).hasFDerivAt
    change fderiv ℝ (fun q => C.X (t,q)) q w = _
    rw [hX]
    exact DFunLike.congr_fun (h₁.comp q (label a).hasFDerivAt).fderiv w
  have hj (w : FaceLabels) : NormalizedPhase.labelIso a (label a w) = join w :=
    (NormalizedPhase.labelIso a).apply_symm_apply (join w)
  have hn (w : FaceLabels) : ‖label a w‖ = ‖join w‖ := by
    rw [← hj,LinearIsometryEquiv.norm_map]
  have hm := hg (label a q) (label a v) (label a w)
  have hp : f.symm (label a q) = C.X (t,q) := (congrFun hX q).symm
  have hi : ⟪join v,join w⟫ = v.1*w.1 + ⟪v.2,w.2⟫ := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_succ]
    exact congrArg₂ (· + ·) (mul_comm _ _) rfl
  rw [hp,roundLabel_eq a,hj,hj,hi,hn,hn,mul_assoc] at hm
  rwa [FaceChart.metric_apply,hd,hd]

/-- The transported chart of the angular labels in any round basis, with comparison two. -/
theorem exists_angularChart (H : Charts h.product (scaled σ (T.u σ)) r) (hr : 128 * r ≤ 1/2)
    {θ : Sphere} (a : AngularBasis θ) : ∃ C : FaceChart T σ θ,
      (∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = angularLabels T σ a (t,x)) ∧ C.Comparison 2 := by
  obtain ⟨e,he,-⟩ := h.label_metric H θ (zero_time T)
  let e₀ : FaceLabels ≃ₘ[ℝ] Space := (label a).toDiffeomorph.trans e.symm
  have hi (x : Space) : e₀.symm x = angularLabels T σ a (0,x) := by
    change (label a).symm (e x) = _
    rw [he]
    rfl
  have h₀ (q : FaceLabels) : T.v σ (0,e₀ q) θ = q.1 := by
    rw [← angularLabels_fst σ a (0,e₀ q),← hi,e₀.symm_apply_apply]
  let C : FaceChart T σ θ := .ofInitial h (h.isFlow σ θ) e₀ h₀
  have hC : ∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = angularLabels T σ a (t,x) := fun t ht x =>
    (hi _).trans (angularLabels_back h σ a ht x).symm
  refine ⟨C,hC,fun t ht q w => ?_⟩
  have hm := h.label_near H hC ht q w w
  rw [real_inner_self_eq_norm_sq,← sq,← sq,join_norm] at hm
  have hn : 0 ≤ w.1^2 + ‖w.2‖^2 := by positivity
  have hm' := hm.trans (mul_le_mul_of_nonneg_right hr hn)
  rw [abs_le] at hm'
  constructor <;> linarith [hm'.1,hm'.2]

/-- The conclusions for both phases of a datum whose phases are reflections of each other at time
zero, from the ray bound and the cap bound on the plus branch. -/
theorem ray_conclusions {A₀ M : ℝ}
    (ha : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
      fun q : Space × Sphere => T.u plus (0,q.1,q.2))
    (hc : NormalData.ChartBounds (fun q : Space × Sphere => T.u plus (0,q.1,q.2)) A₀)
    (hs : ∀ (x : Space) (θ : Sphere), T.u minus (0,x,θ) = -T.u plus (0,x,-θ))
    (hM : ∀ (θ : Sphere) (x : Space), |Real.log (T.b plus (0,x) θ)| +
      ‖angularD (fun ν => Real.log (T.b plus (0,x) ν)) θ‖ +
        ‖angularGram T plus (0,x) θ - innerSL ℝ‖ ≤ M) (h₀ : M ≤ r)
    (hR : ∀ (θ : Sphere) (c : ℝ) (γ : ℝ → Space), IsRay T plus θ c γ →
      raySum T plus θ S γ ≤ ENNReal.ofReal r) (hr : r ∈ Icc (0:ℝ) (1/1000)) :
    Conclusions h.product (fun q => T.u plus (0,q.1,q.2)) r T.u := by
  refine NormalizedPhase.conclusions ha hc (fun σ => h.signed_phase hs σ) (M := Λ)
    ((inv_le_one_of_one_le₀ h.one).trans h.one) (fun t ht x v => ?_) hr (h.ray_test hR)
    (h.initial_test hM h₀)
  have hv := (h.comparison t ht x v).2
  rw [← h.product_slice] at hv
  exact (NormalizedPhase.form_apply _ v v).symm.trans_le hv

end UniformDatum

end Curvature.Strategy.Provisional
