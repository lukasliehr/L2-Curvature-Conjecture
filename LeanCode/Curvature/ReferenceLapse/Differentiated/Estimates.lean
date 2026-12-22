import Curvature.ReferenceLapse.Differentiated.Leaf
import Curvature.ReferenceLapse.Low.Estimates

/-!
# Differentiated lapse bounds in a normal product

Lemma `st:reference-lapse:differentiated:estimates`. The path `t ↦ 1-n(t,·)` is continuously
differentiable in the scalar energy space, one-sided at included endpoints, so its norm derivative
represents `-∂ₜn` on every leaf. The bounds of `Differentiated.Leaf` and `Low.Estimates` apply with
the threshold `lapseThreshold Λ`. The bound assumed for the space-time curvature is not used.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open GlobalChart (sobolevFactor)
open Green.LogLapse (P R)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open NormalEquation (second lapseRate extension_at)
open Optical.AngularGeometry (NormalSlab)
open Optical.AngularGeometry.NormalSlab (nontrivial)
open Sobolev (ScalarEnergy classicalGradient)
open Tensor (ofFormField)
open scoped Sobolev.Homogeneous

local notation "I" => 𝓘(ℝ,X)

/-- The path of the lapse defects in the scalar energy space is continuously differentiable. -/
def LapsePath {J : Time.Domain} (D : NormalSlab J X X) : Prop :=
  ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w J.carrier ∧
    ∀ t ∈ J.carrier, ⇑(ScalarEnergy.value (w t)) =ᵐ[volume] fun x => 1 - D.n (t,x)

variable {J : Time.Domain} {t Λ η : ℝ}

/-- The lapse is differentiable in time at every point of a leaf. -/
theorem lapse_differentiable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] {D : NormalSlab J X M} (ht : t ∈ J.carrier) (x : M) :
    DifferentiableWithinAt ℝ (fun s => D.n (s,x)) J.carrier t := by
  have hx := mem_chart_source X x
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht
    (chart_mem_maximalAtlas («I» := I) (n := ∞) x) hx
  set y := chartAt X x x with hy
  have hd := (e.block.lapse.contDiffAt (e.block.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hc : HasDerivAt (fun s : ℝ => (s,y)) ((1:ℝ),(0:X)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h₁ : HasDerivAt (fun s => n (s,y)) (fderiv ℝ n (t,y) (1,0)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t hc
  have h₂ : (fun s => D.n (s,x)) =ᶠ[𝓝[J.carrier] t] fun s => n (s,y) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (e.block.isOpen.mem_nhds hz))] with s hs hs'
    have h₃ : n (s,y) = D.n (s,(chartAt X x).symm y) := e.lapse ⟨⟨hs,mem_univ _⟩,hs'⟩
    rw [h₃,hy,(chartAt X x).left_inv hx]
  exact h₁.hasDerivWithinAt.differentiableWithinAt.congr_of_eventuallyEq h₂
    (h₂.eq_of_nhdsWithin ht)

/-- The rate of the lapse belongs to the scalar energy space on every leaf. -/
theorem rate_energySpace {D : NormalSlab J X X} (hp : LapsePath D) (ht : t ∈ J.carrier) :
    ∃ u : ScalarEnergy, ⇑(ScalarEnergy.value u) =ᵐ[volume] lapseRate D t := by
  obtain ⟨w,hw,hv⟩ := hp
  refine ⟨-derivWithin w J.carrier t,?_⟩
  have h₁ := path_rate ht (Time.uniqueDiff J.connected (nontrivial J) t ht)
    ((hw t ht).differentiableWithinAt one_ne_zero) hv
    fun x => (lapse_differentiable ht x).const_sub 1
  rw [map_neg]
  filter_upwards [h₁,Lp.coeFn_neg (ScalarEnergy.value (derivWithin w J.carrier t))] with x hx hx'
  rw [hx',Pi.neg_apply,hx,derivWithin_const_sub,neg_neg]
  rfl

/-- The constant of the lemma. -/
def diffFactor (Λ : ℝ) : ℝ :=
  lowFactor Λ + (Λ ^ (5/4:ℝ) + sobolevFactor Λ + (2 + 4 * (sobolevFactor Λ * supFactor Λ))) *
    rateFactor Λ + (2 * cubicFactor Λ + 4 * (sobolevFactor Λ * supFactor Λ * rateFactor Λ))

theorem lowFactor_nonneg (hΛ : 1 ≤ Λ) : 0 ≤ lowFactor Λ := by
  have hS₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev hΛ)
  have hG₀ : 0 ≤ gradientFactor Λ := zero_le_one.trans (one_le_gradientFactor hΛ)
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans (one_le_supFactor hΛ)
  unfold lowFactor ambientFactor
  positivity

/-- The bounds for the rate on one leaf of the product, with the explicit constant. -/
theorem slab_rate {D : NormalSlab J X X} (hΛ : 1 ≤ Λ) (h₀ : 0 ≤ η) (hη : η ≤ lapseThreshold Λ)
    (hv : D.Vacuum) (hm : D.Maximal) (hp : LapsePath D) (ht : t ∈ J.carrier)
    (hc : Comparable (D.h t) Λ) (hl : Tendsto (fun x => D.n (t,x)) (cocompact X) (𝓝 1))
    (hb : eLpNorm (R (D.riemannian t ht)) 2 (volumeMeasure (D.riemannian t ht)) +
      tensorH1 (D.riemannian t ht) (ofFormField (second D t)) ≤ ENNReal.ofReal η) :
    RateBounds (D.riemannian t ht) (Diffeomorph.refl I X ∞) (NormalEquation.lapse D t)
      (lapseRate D t) Λ η := by
  have hc' : Comparable (GlobalChart.metric (D.h t) (Diffeomorph.refl I X ∞)) Λ := by
    rw [chart_refl]
    exact hc
  obtain ⟨u,hu⟩ := rate_energySpace hp ht
  exact rate_bounds hΛ h₀ (hη.trans (lapseThreshold_le Λ)) hv hm ht _ hc' hb
    (slab_bounds hΛ h₀ hη hv hm ht _ hc' hl hb).1 hu

/-- The bounds on one leaf of the product, with the explicit constant. -/
theorem differentiated_bounds {D : NormalSlab J X X} (hΛ : 1 ≤ Λ) (h₀ : 0 ≤ η)
    (hη : η ≤ lapseThreshold Λ) (hv : D.Vacuum) (hm : D.Maximal) (hp : LapsePath D)
    (ht : t ∈ J.carrier) (hc : Comparable (D.h t) Λ)
    (hl : Tendsto (fun x => D.n (t,x)) (cocompact X) (𝓝 1))
    (hb : eLpNorm (R (D.riemannian t ht)) 2 (volumeMeasure (D.riemannian t ht)) +
      tensorH1 (D.riemannian t ht) (ofFormField (second D t)) ≤ ENNReal.ofReal η) :
    let hg := D.riemannian t ht
    let n : X → ℝ := fun x => D.n (t,x)
    let q : X → ℝ := fun x => Real.log (D.n (t,x))
    let w : X → ℝ := fun x => derivWithin (fun s => D.n (s,x)) J.carrier t
    let Tn : X → ℝ := fun x => w x / n x
    (∀ x, 1/2 ≤ n x ∧ n x ≤ 1) ∧
    eLpNorm (classicalGradient w) 2 volume + eLpNorm w 6 (volumeMeasure hg) +
      eLpNorm (hg.differentialNorm Tn) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (diffFactor Λ * η) ∧
    eLpNorm (fun x => n x - 1) ⊤ (volumeMeasure hg) +
      eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg) +
      eLpNorm (hg.differentialNorm n) ⊤ (volumeMeasure hg) +
      eLpNorm (P hg n) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (diffFactor Λ * η) ∧
    eLpNorm (hg.differentialNorm q) 3 (volumeMeasure hg) +
      eLpNorm (hg.differentialNorm q) 6 (volumeMeasure hg) ≤ ENNReal.ofReal (diffFactor Λ * η) ∧
    eLpNorm (fun x => ambientLength D (t,x)) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal (diffFactor Λ * η) ∧
    (∀ y : Diffeomorph I I X X ∞, Close (D.h t) y →
      eLpNorm (hg.differentialNorm Tn) 3 (volumeMeasure hg) ≤ ENNReal.ofReal (diffFactor Λ * η)) ∧
    ∀ x, 0 ≤ 1 - n x ∧ 1 - n x ≤ 9 * (4 / √3 * Λ ^ (3/2:ℝ)) ^ 3 * η ^ 2 := by
  intro hg n q w Tn
  obtain ⟨hd,hr,b₁,b₂,b₃⟩ := low_bounds hΛ h₀ hη hv hm ht hc hl hb
  have L := slab_rate hΛ h₀ hη hv hm hp ht hc hl hb
  have h₁ : η ≤ 1 := hη.trans (lapseThreshold_le Λ)
  have hsq : η^2 ≤ η := by nlinarith only [h₀,h₁]
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have hS₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev hΛ)
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans (one_le_supFactor hΛ)
  have hE₀ := rateFactor_nonneg hΛ
  have hC₀ := cubicFactor_nonneg hΛ
  have hL₀ := lowFactor_nonneg hΛ
  have hA₀ : 0 ≤ (Λ ^ (5/4:ℝ) + sobolevFactor Λ +
      (2 + 4 * (sobolevFactor Λ * supFactor Λ))) * rateFactor Λ := by positivity
  have hB₀ : 0 ≤ 2 * cubicFactor Λ + 4 * (sobolevFactor Λ * supFactor Λ * rateFactor Λ) := by
    positivity
  have hle : ENNReal.ofReal (lowFactor Λ * η) ≤ ENNReal.ofReal (diffFactor Λ * η) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ h₀)
    unfold diffFactor
    linarith only [hA₀,hB₀]
  refine ⟨hr,?_,b₁.trans hle,b₂.trans hle,b₃.trans hle,fun y hy => ?_,hd⟩
  · refine (add_le_add (add_le_add L.flat L.six) L.quotient).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ := mul_le_mul_of_nonneg_left hsq hA₀
    have h₃ := mul_nonneg hL₀ h₀
    have h₄ := mul_nonneg hB₀ h₀
    unfold diffFactor
    linarith only [h₂,h₃,h₄]
  · refine (L.cubic y hy).trans (ENNReal.ofReal_le_ofReal ?_)
    have h₂ := mul_le_mul_of_nonneg_left hsq hB₀
    have h₃ := mul_nonneg hL₀ h₀
    have h₄ := mul_nonneg hA₀ h₀
    unfold diffFactor
    linarith only [h₂,h₃,h₄]

/-- **Lemma** `st:reference-lapse:differentiated:estimates`. The tolerance `δ_*` is
`chartTolerance`, and `Close g y` is the bound `‖g-e‖_{L^∞(dy;op)} ≤ δ_*` in the chart `y`. The
constant and the threshold are chosen before the time interval, the slab and the size `η`, and
`η = 0` is allowed. Each leaf needs its own chart `y` only for its own cubic bound. The function
`∂ₜn / n` is the derivative of the lapse along the unit normal `T`. -/
theorem differentiated_estimates (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∃ C η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
    ∀ (J : Time.Domain) (D : NormalSlab J X X), D.Vacuum → D.Maximal → LapsePath D →
      (∀ t ∈ J.carrier, Comparable (D.h t) Λ) →
      (∀ t ∈ J.carrier, Tendsto (fun x => D.n (t,x)) (cocompact X) (𝓝 1)) →
      ∀ η : ℝ, 0 ≤ η → η ≤ η₀ →
      (∀ (t : ℝ) (ht : t ∈ J.carrier), eLpNorm (R (D.riemannian t ht)) 2
        (volumeMeasure (D.riemannian t ht)) + tensorH1 (D.riemannian t ht)
          (ofFormField (second D t)) ≤ ENNReal.ofReal η) →
      ∀ (t : ℝ) (ht : t ∈ J.carrier),
        let hg := D.riemannian t ht
        let n : X → ℝ := fun x => D.n (t,x)
        let q : X → ℝ := fun x => Real.log (D.n (t,x))
        let w : X → ℝ := fun x => derivWithin (fun s => D.n (s,x)) J.carrier t
        let Tn : X → ℝ := fun x => w x / n x
        (∀ x, 1/2 ≤ n x ∧ n x ≤ 1) ∧
        eLpNorm (classicalGradient w) 2 volume + eLpNorm w 6 (volumeMeasure hg) +
          eLpNorm (hg.differentialNorm Tn) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (C * η) ∧
        eLpNorm (fun x => n x - 1) ⊤ (volumeMeasure hg) +
          eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg) +
          eLpNorm (hg.differentialNorm n) ⊤ (volumeMeasure hg) +
          eLpNorm (P hg n) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (C * η) ∧
        eLpNorm (hg.differentialNorm q) 3 (volumeMeasure hg) +
          eLpNorm (hg.differentialNorm q) 6 (volumeMeasure hg) ≤ ENNReal.ofReal (C * η) ∧
        eLpNorm (fun x => ambientLength D (t,x)) 2 (volumeMeasure hg) ≤
          ENNReal.ofReal (C * η) ∧
        (∀ y : Diffeomorph I I X X ∞, Close (D.h t) y →
          eLpNorm (hg.differentialNorm Tn) 3 (volumeMeasure hg) ≤ ENNReal.ofReal (C * η)) ∧
        ∀ x, 0 ≤ 1 - n x ∧ 1 - n x ≤ 9 * (4 / √3 * Λ ^ (3/2:ℝ)) ^ 3 * η ^ 2 :=
  ⟨diffFactor Λ,lapseThreshold Λ,lapseThreshold_pos hΛ,lapseThreshold_le Λ,
    fun _ _ hv hm hp hc hl _ h₀ hη hb t ht =>
      differentiated_bounds hΛ h₀ hη hv hm hp ht (hc t ht) (hl t ht) (hb t ht)⟩

end Curvature.ReferenceLapse
