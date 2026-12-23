import Curvature.LowReference.Normal.Result
import Curvature.Terminal.Entry.Result
import Curvature.Terminal.ReferenceCrossing.Basic

/-!
# Uniform geometric data of provisional products

For `st:fd180-6:attain`, step 3. Every provisional product of a signed datum with
`max(η,β) ≤ δ_pre` has the metric comparison two and `‖Ric(g(t))‖₂ ≤ C_L m ≤ C_L` on every leaf, by
the normal record of `st:fd180-5:normal` and the exterior bounds. The bounds (B3) and (B4) at
`m = Mε` are part of provisionality. The comparison two of the phase charts is the statement on the
slice charts of `st:fd180-5:labels`, here the hypothesis `SliceCharts`. So the product satisfies the
conditions of `st:a20-reference-supplier:crossing` with `Λ = C_Φ = 2` and `K = C_L`.
-/

open MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceCrossing

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Space Sphere)
open Dispersive (angularD)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected (SignedDatum comparisonPrefix)
open NormalRecord (PrefixParameters Record)
open Optical (PhaseSpace)
open Optical.NormalData (Sign)
open Restart.GraphSlab (interval lengthSup)
open Strategy.Label

local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {V : PrefixParameters p}

/-- The comparison two of `st:fd180-5:labels` for one normal record: at every time and for each sign
the slice chart `(u_σ,d_ωu_σ)` is a diffeomorphism onto `ℝ ⊕ T*_ω𝕊²`, and the metric in it lies
between one half and twice the product metric. -/
def SliceCharts {ε : ℝ} (N : Record.{u} V.multipliers ε) : Prop :=
  ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 N.S, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
    (∀ x, e x = WithLp.toLp 2
      (N.phases.u σ (t,x,θ),angularD (fun ν => N.phases.u σ (t,x,ν)) θ)) ∧
    ∀ y Y, 2⁻¹ * ‖Y‖^2 ≤
        N.datum.framed.g (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ∧
      N.datum.framed.g (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤ 2 * ‖Y‖^2

variable (h : V.Admissible.{u}) {η₀ : ℝ} {hη : η₀ ∈ Ioc (0:ℝ) 1}
    {Y : SignedDatum A (h.signedNumbers hη)} (hδ : max Y.η Y.β ≤ V.δpre)
    {hY : Y.Prepared V.common.cap.input} {S : ℝ} (R : Y.ProvisionalProduct.{u} hY S)

/-- The framed product of the normal record is the one of the product in its labels. -/
theorem record_prefix : Coulomb.TimeRecord.Prefix R.product.product
    (h.normalRecord hδ R).datum.framed :=
  (h.normal_geometry hδ R).product.2.2.2.2.2.2

include hδ

/-- `I/2 ≤ g(t) ≤ 2I` in the labels. -/
theorem provisional_comparable {t : ℝ} (ht : t ∈ Icc 0 S) :
    MetricWeights.Comparable (R.product.product.leafMetric t) 2 := by
  intro x v
  have hg : (h.normalRecord hδ R).datum.framed.g (t,x) = R.product.product.g (t,x) :=
    (record_prefix h hδ R).g ⟨ht,mem_univ x⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (h.normal_geometry hδ R).metric t ht x v
  rw [hg] at h₂ h₃
  refine ⟨?_,h₃.trans h₄⟩
  rw [← one_div]
  exact h₁.trans h₂

/-- `‖Ric(g(t))‖₂ ≤ C_L m ≤ C_L` on every leaf. -/
theorem provisional_ricci (hm : Y.m ≤ 1) (s : interval R.product.positive) :
    Coulomb.IsRicci (R.product.development.datum s).metric V.low.exterior.C := by
  have H := (h.normal_geometry hδ R).outputs
  have hr := H.leaf (t := s.val) s.property
  have h₁ : Coulomb.IsRicci ((h.normalRecord hδ R).datum.normalData.leaf_riemannian s.property)
      V.low.exterior.C := by
    rw [Coulomb.IsRicci,← IsRiemannian.tensorL2_ricci]
    refine ((le_self_add.trans hr).trans (ENNReal.ofReal_le_ofReal ?_))
    have hq : (h.normalRecord hδ R).q.m = Y.m := (h.normal_geometry hδ R).sizes.2.2.1
    rw [hq]
    exact mul_le_of_le_one_right (zero_le_one.trans V.low.exterior.one_le_C) hm
  let e : (R.product.development.datum s).M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X :=
    (R.product.development.slice s).symm
  have h₂ := R.product.development.product.metric_pullback R.product.development.space s
  have h₃ : (h.normalRecord hδ R).datum.normalData.leafMetric s.val =
      R.product.development.product.metric s.val :=
    funext fun x => (record_prefix h hδ R).g ⟨s.property,mem_univ x⟩
  exact BufferWindow.ricci_pull e (R.product.development.datum s).metric _
    ((congrArg (inducedField S₃ S₃ e) (h₃.trans h₂)).trans
      (Entry.induced_symm (R.product.development.slice s) _)) h₁

/-- The comparison two of the phase charts, from the statement on the slice charts. -/
theorem provisional_charts (hc : SliceCharts (h.normalRecord hδ R)) :
    ChartComparison R.product.phases 2 := by
  have key (σ : Sign) {t : ℝ} (ht : t ∈ Icc 0 S) (w : Sphere) :
      ∃ e : Space ≃ₘ[ℝ] PhaseSpace w, ⇑e = Optical.NormalData.Ψ (R.product.phases.u σ) t w ∧
        ∀ y Y, 2⁻¹ * ‖Y‖^2 ≤
            R.product.product.g (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ∧
          R.product.product.g (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤
            2 * ‖Y‖^2 := by
    obtain ⟨e,he,hb⟩ := hc σ w t ht
    refine ⟨e,(funext he).trans (R.product.space_chart σ ht w),fun y Y => ?_⟩
    have hg : (h.normalRecord hδ R).datum.framed.g (t,e.symm y) =
        R.product.product.g (t,e.symm y) := (record_prefix h hδ R).g ⟨ht,mem_univ _⟩
    rw [← hg]
    exact hb y Y
  refine ⟨one_le_two,fun σ t ht w => (key σ ht w).imp fun _ he => he.1,fun σ t ht w x v => ?_⟩
  obtain ⟨e,he,hb⟩ := key σ ht w
  have hd : fderiv ℝ e.symm (e x) (fderiv ℝ e x v) = v := by
    have h₁ : HasFDerivAt (e.symm ∘ e) ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) x :=
      ((e.symm.contDiff.differentiable (by simp)) (e x)).hasFDerivAt.comp x
        ((e.contDiff.differentiable (by simp)) x).hasFDerivAt
    rw [show (e.symm ∘ e : Space → Space) = id from funext e.symm_apply_apply] at h₁
    exact congrArg (fun L : Space →L[ℝ] Space => L v) (h₁.unique (hasFDerivAt_id x))
  have hb' := hb (e x) (fderiv ℝ e x v)
  rw [hd,e.symm_apply_apply,he] at hb'
  exact hb'

/-- **The conditions of the crossing lemma** for a provisional product, with `Λ = C_Φ = 2` and
`K = C_L`, given the bounds of the second form and of the sizes before the last time. -/
theorem provisional_crossable (hc : SliceCharts (h.normalRecord hδ R)) (hm : Y.m ≤ 1) {H : ℝ}
    {B : ℕ → ℝ} (hH : ∀ s : interval R.product.positive, s.val < S →
      lengthSup (R.product.development.datum s) ≤ ENNReal.ofReal H ∧
        ∀ j, (R.product.development.datum s).P j ≤ ENNReal.ofReal (B j)) :
    Crossable R.product 2 V.low.exterior.C 2 H Y.m B where
  second s hs := (hH s hs).1
  sizes s hs := (hH s hs).2
  comparable t ht := provisional_comparable h hδ R (Ico_subset_Icc_self ht)
  ricci s _ := provisional_ricci h hδ R hm s
  charts r h₀ hr := comparisonPrefix (R.product.restrict_prefix h₀ hr.le)
    (provisional_charts h hδ R hc)
  connection r h₀ hr := connection_of_bootstrap R.product h₀ hr.le R.product.spacePhases.fixed
    (mul_nonneg (zero_le_one.trans (h.signedNumbers hη).one_le) Y.scales.2.2.2.2.2.1.1.le)
    (R.provisional.bootstrap r h₀ hr.le (some b3) (by decide))
    (R.provisional.bootstrap r h₀ hr.le (some b4) (by decide))

end Curvature.Terminal.ReferenceCrossing
