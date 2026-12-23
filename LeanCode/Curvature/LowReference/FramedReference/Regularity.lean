import Curvature.LowReference.FramedReference.Reference
import Curvature.LowReference.TimeWindow.Bootstrap
import Curvature.Strategy.Selected.Phases

/-!
# Regularity and phase charts of a selected product

For `st:a30-framed-reference:windows`. The labels of the initial leaf determine the normal product.
So the lapse, the metric and the frame of the slab in these labels are those of the selected
product. The verification on framed windows gives both regularity fields for the potential of the
product, which is unique, and the finite chart comparison of the phases holds for the phases on the
spacetime with the same constant. The distortion of the slab in the labels is `D(s)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.FramedReference

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Bel (ChartPoint)
open Coulomb.TimeRecord (LabelRecord Prefix lpPath_congr)
open DivCurl (arrayNorm)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Labels (e_push framed metric_push push push_apply push_bijective slide)
open Strategy (Pair Slab)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

universe u

section Same

variable (S : Slab.{u}) {F F' : ℝ × X → S.M}
  (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
  (P' : NormalLapse.Product (V := X) A₄ S.g S.J S.t F') (hF : ∀ z ∈ slab S.τ, F' z = F z)

include hF

theorem same_push {z : ChartPoint} (hz : z ∈ slab S.τ) (v : ChartPoint) :
    (push A₄ S.g S.t F' z v : E₄) = push A₄ S.g S.t F z v := by
  have he : NormalLapse.leaf F' z.1 = NormalLapse.leaf F z.1 :=
    funext fun x => hF (z.1,x) ⟨hz.1,mem_univ _⟩
  have hl : (slide A₄ F' z v.2 : E₄) = slide A₄ F z v.2 :=
    congrArg (fun f : X → S.M => (mfderiv S₃ A₄ f z.2 v.2 : E₄)) he
  have hn : (normalVelocity A₄ S.g S.t (F' z) : E₄) = normalVelocity A₄ S.g S.t (F z) :=
    congrArg (fun p => (normalVelocity A₄ S.g S.t p : E₄)) (hF z hz)
  rw [push_apply,push_apply]
  exact congrArg₂ (· + ·) (congrArg (v.1 • ·) hn) hl

/-- Two label maps that agree on the slab give the same framed product there. -/
theorem same_prefix : Prefix (framed P S.setting) (framed P' S.setting) where
  le := le_rfl
  n z hz := congrArg S.n (hF z hz)
  g z hz := by
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h₁ : ∀ B : Optical.Lapse.Fields S.τ, B.g z v w = B.metric z (0,v) (0,w) := fun B => by
      rw [B.metric_apply]
      ring
    have h (p q : S.M) (hp : p = q) (a b a' b' : E₄) (ha : a = a') (hb : b = b') :
        S.g p a b = S.g q a' b' := by
      subst hp ha hb
      rfl
    rw [h₁,h₁]
    refine (metric_push P' hz (0,v) (0,w)).trans (Eq.trans ?_ (metric_push P hz (0,v) (0,w)).symm)
    exact h _ _ (hF z hz) _ _ _ _ (same_push S hF hz _) (same_push S hF hz _)
  e μ z hz := by
    refine (push_bijective P hz).injective ?_
    refine Eq.trans ?_ (e_push (P := P) (C := S.setting) hz μ).symm
    refine (same_push S hF hz _).symm.trans ?_
    refine (e_push (P := P') (C := S.setting) hz μ).trans ?_
    exact congrArg (fun p => (S.e μ p : E₄)) (hF z hz)

/-- Field (2) of the regularity record depends on the labels only through their values. -/
theorem same_record {V : Fin 3 × Pair → S.M → ℝ} (h : LabelRecord S P V) : LabelRecord S P' V := by
  have p := same_prefix S P P' hF
  let B := framed P S.setting
  let B' := framed P' S.setting
  have h₁ (k : Pair) : EqOn (B'.pairs₀ k) (B.pairs₀ k) (slab S.τ) := p.conn _ _ _
  have hd := B.d_smooth B.pairs₀_smooth
  have h₂ := p.d B.pairs₀_smooth h₁
  have ht (k : Pair) : ContDiffOn ℝ ∞ (B.dt B.pairs₀ k) (slab S.τ) :=
    ((B.pairs₀_smooth k).fderivWithin B.unique (by simp)).clm_apply B.T_smooth
  have h₃ := p.dt B.pairs₀_smooth h₁
  refine ⟨h.potential,p.meet h.temporal h₁,p.meet h.gradient h₂,p.path h.second (p.d hd h₂),
    p.path h.time h₃,p.path h.time_gradient (p.d ht h₃),?_⟩
  refine lpPath_congr h.wave fun t ht => funext fun x => spaceGradient_congr (fun z hz => ?_)
    ⟨ht,mem_univ _⟩
  exact congrArg (WithLp.toLp 2) (funext fun k => congrArg (S.setting.box (V k)) (hF z hz).symm)

end Same

/-- The scalar `n|k|` of a prefix of a framed product is unchanged. -/
theorem prefix_rate {S r : ℝ} {B : Framed S} {B' : Framed r} (p : Prefix B B') {t : ℝ}
    (ht : t ∈ Icc 0 r) (x : X) :
    LeafHessian.slabRate B'.product t x = LeafHessian.slabRate B.product t x := by
  have ht' : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans p.le⟩
  have hz : ((t,x) : ChartPoint) ∈ slab r := ⟨ht,mem_univ _⟩
  rw [B'.slabRate_eq ht,B.slabRate_eq ht',B'.K_eq ht,B.K_eq ht',p.n hz]
  exact congrArg (B.n (t,x) * ·) (congrArg arrayNorm (funext fun k => p.kk _ _ hz))

end Curvature.LowReference.FramedReference

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Bel (ChartPoint)
open Coulomb.TimeRecord (Prefix WindowConclusion WindowInput WindowRegularity framed_labels
  framed_window label_record_iff)
open FramedReference (prefix_rate same_prefix same_record)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.NormalData (Ψ slice)
open Terminal (ChartComparison InputChoices PreparedInput)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)

/-- The normal coordinates `(t,x) ↦ X(t,ι₀ x)` of the slab are the product map. -/
theorem coords_eq {z : ChartPoint} (hz : z ∈ Optical.Lapse.slab a) :
    R.slab.coords R.label z = R.F z :=
  Coulomb.TimeRecord.coords_initial R.slab (framed_labels R.framed) hz

/-- The framed product of the slab in the labels is the selected product. -/
theorem label_prefix : Prefix R.product (R.slab.framed R.label) :=
  same_prefix R.slab (framed_labels R.framed) (R.slab.coords_product R.label) fun _ hz =>
    R.coords_eq hz

/-- The verification on framed windows, for the potential of the product. -/
theorem verified : WindowConclusion R.framed R.phases R.B := by
  obtain ⟨Λ,ν,h⟩ := R.bounds
  obtain ⟨V,hV⟩ := framed_window R.framed R.phases (WindowInput.of_bounds h)
  obtain rfl : R.B = V := hV.unique R.B R.potential
  exact hV

/-- Both fields of `st:fm180-3:window-regularity` hold on the whole interval `[0,a]`, `a ≤ 1`, for
the potential of the product. -/
theorem regularity (ha : a ≤ 1) : WindowRegularity R.slab R.label R.B where
  time := ha
  coulomb := R.framed.coulomb
  spatial := R.label_prefix.spatial R.verified.spatial
  temporal := (label_record_iff R.slab R.label R.B).mpr (same_record R.slab
    (framed_labels R.framed) (R.slab.coords_product R.label) (fun _ hz => R.coords_eq hz)
      R.verified.temporal)

/-- The slice charts of the phases on the spacetime are those of the product. -/
theorem space_chart (σ : Strategy.Sign) {t : ℝ} (ht : t ∈ Icc 0 a) (w : Angular.Sphere) :
    Ψ ((R.spacePhases.inLabels R.label).u σ) t w = Ψ (R.phases.u σ) t w := by
  refine congrArg (fun s => Optical.phaseMap s w) (funext fun q => ?_)
  have hz : ((t,q.1) : ChartPoint) ∈ Optical.Lapse.slab a := ⟨ht,mem_univ _⟩
  refine (congrArg (fun y => R.spacePhases.u σ (y,q.2)) (R.coords_eq hz)).trans ?_
  exact slabPhases_labels R.framed R.phases σ hz q.2

/-- The chart comparison of the product holds for the phases on the spacetime, with the same
constant. -/
theorem space_comparison {C : ℝ} (h : ChartComparison R.phases C) :
    ChartComparison (R.spacePhases.inLabels R.label) C where
  one_le := h.one_le
  diffeomorphic σ t ht w := by
    rw [R.space_chart σ ht w]
    exact h.diffeomorphic σ t ht w
  compared σ t ht w x v := by
    rw [R.space_chart σ ht w,R.label_prefix.g (show (t,x) ∈ Optical.Lapse.slab a from
      ⟨ht,mem_univ _⟩)]
    exact h.compared σ t ht w x v

/-- The distortion of the slab in its labels is `D(s) = sup_x ∫₀ˢ n|k| dt` of the product. -/
theorem distortion_eq {s : ℝ} (hs : s ≤ a) :
    LeafHessian.distortion (R.slab.coords_product R.label) s = R.distortion s := by
  refine iSup_congr fun x => setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have ht' : t ∈ Icc 0 a := ⟨ht.1,ht.2.trans hs⟩
  exact congrArg ENNReal.ofReal ((TimeWindow.rate_framed (R.slab.coords_product R.label) ht'
    x).trans (prefix_rate R.label_prefix ht' x))

end SelectedProduct

end Curvature.LowReference.Selected
