import Curvature.Strategy.Provisional.FluxCut
import Curvature.Strategy.Reference.Setting
import Curvature.Strategy.Selected.LabelMap

/-!
# A prefix of a slab in the labels of the full slab

For `st:fd152-4:scalar`. The restriction of a slab to `[0,r]` has the normal product of the full
slab in the same labels. The metric, the frame, the connection entries and the leaf measures of the
label product cut at the time r are the pullbacks of those of the restricted slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Curvature.Optical.Slab ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Slab

open Bel (ChartPoint ChartSpace)
open Optical
open Optical.Lapse.Labels
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Provisional (slab_subset)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => 𝓡∂ 4
local notation "E₃" => Harmonic.X
local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "A" => Optical.NormalizedPhase.Interval.model

universe u
variable (S : Slab.{u}) (Ψ : E₃ ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {r : ℝ} (hr : r ∈ Ioc 0 S.τ)

/-- The slab over the prefix `[0,r]`. -/
abbrev initial : Slab.{u} := S.restrict hr.1 hr.2

/-- The normal product of the prefix in the labels of the full slab. -/
def prefixMap : ℝ × E₃ → (S.initial hr).M :=
  (S.initial hr).coords (S.restrictLabels Ψ hr.1 hr.2)

theorem prefixMap_product : NormalLapse.Product (V := E₃) A₄ (S.initial hr).g
    (Time.Domain.closedInterval hr.1) (S.initial hr).t (S.prefixMap Ψ hr) :=
  (S.initial hr).coords_product _

variable {z : ChartPoint} (hz : z ∈ Lapse.slab r)
include hz

theorem prefixMap_inc : S.inc hr.1 hr.2 (S.prefixMap Ψ hr z) = S.coords Ψ z :=
  S.restrict_coords Ψ hr.1 hr.2 hz.1 z.2

theorem prefixMap_time : (S.initial hr).t (S.prefixMap Ψ hr z) = z.1 :=
  (S.prefixMap_product Ψ hr).level z.1 hz.1 z.2

/-- The push of the normal coordinates commutes with the inclusion. -/
theorem prefixMap_push (v : ChartPoint) :
    (mfderiv A₄ A₄ (S.inc hr.1 hr.2) (S.prefixMap Ψ hr z)
      (push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z v) : E₄) =
        push A₄ S.g S.t (S.coords Ψ) z v := by
  have hp := S.prefixMap_inc Ψ hr hz
  have hn : (mfderiv A₄ A₄ (S.inc hr.1 hr.2) (S.prefixMap Ψ hr z) (normalVelocity A₄
      (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr z)) : E₄) =
        normalVelocity A₄ S.g S.t (S.coords Ψ z) :=
    ((S.cutting hr.1 hr.2).normalVelocity S.metric S.maximal.slab.clock
      (S.prefixMap Ψ hr z)).trans
        (congrArg (fun p => (normalVelocity A₄ S.g S.t p : E₄)) hp)
  have hs : (mfderiv A₄ A₄ (S.inc hr.1 hr.2) (S.prefixMap Ψ hr z)
      (slide A₄ (S.prefixMap Ψ hr) z v.2) : E₄) = slide A₄ (S.coords Ψ) z v.2 := by
    have he : NormalLapse.leaf (S.coords Ψ) z.1 =
        S.inc hr.1 hr.2 ∘ NormalLapse.leaf (S.prefixMap Ψ hr) z.1 := funext fun x =>
      (S.restrict_coords Ψ hr.1 hr.2 hz.1 x).symm
    have hl : MDifferentiableAt S₃ A₄ (NormalLapse.leaf (S.prefixMap Ψ hr) z.1) z.2 :=
      ((S.prefixMap_product Ψ hr).leaf_smooth hz.1).mdifferentiable (by simp) z.2
    have hd := mfderiv_comp_apply z.2
      ((S.inc_smooth hr.1 hr.2).mdifferentiable (by simp) _) hl v.2
    refine hd.symm.trans ?_
    exact congrArg (fun f : E₃ → S.M => (mfderiv S₃ A₄ f z.2 v.2 : E₄)) he.symm
  rw [push_apply,map_add,map_smul]
  exact congrArg₂ (· + ·) (congrArg (v.1 • ·) hn) hs

/-- The coordinate frame of the full slab is the one of the prefix. -/
theorem prefixMap_frame (μ : Fin 4) :
    push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z ((S.framed Ψ).e μ z) =
      (S.initial hr).e μ (S.prefixMap Ψ hr z) := by
  have hz' : z ∈ Lapse.slab S.τ := slab_subset hr.2 hz
  refine ((S.cutting hr.1 hr.2).invertible (S.prefixMap Ψ hr z)).injective ?_
  refine (S.prefixMap_push Ψ hr hz _).trans ?_
  refine (e_push (P := S.coords_product Ψ) (C := S.setting) hz' μ).trans ?_
  refine Eq.trans ?_ (S.inc_frame hr.1 hr.2 μ (S.prefixMap Ψ hr z)).symm
  exact congrArg (fun p => (S.e μ p : E₄)) (S.prefixMap_inc Ψ hr hz).symm

/-- The metric of the label product is the metric of the prefix on the pushed vectors. -/
theorem prefixMap_metric (v w : ChartPoint) : (S.framed Ψ).metric z v w =
    (S.initial hr).g (S.prefixMap Ψ hr z)
      (push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z v)
      (push A₄ (S.initial hr).g (S.initial hr).t (S.prefixMap Ψ hr) z w) := by
  have hz' : z ∈ Lapse.slab S.τ := slab_subset hr.2 hz
  refine (metric_push (S.coords_product Ψ) hz' v w).trans ?_
  refine Eq.trans ?_ (S.inc_metric hr.1 hr.2 (S.prefixMap Ψ hr z) _ _).symm
  have h (p q : S.M) (hp : p = q) (a b a' b' : E₄) (ha : a = a') (hb : b = b') :
      S.g p a b = S.g q a' b' := by
    subst hp ha hb
    rfl
  exact h _ _ (S.prefixMap_inc Ψ hr hz).symm _ _ _ _ (S.prefixMap_push Ψ hr hz v).symm
    (S.prefixMap_push Ψ hr hz w).symm

/-- Frame derivatives of a scalar of the prefix, in the labels of the full slab. -/
theorem prefixMap_D {ψ : (S.initial hr).M → ℝ} (hψ : SmoothScalar A₄ ψ) {φ : ChartPoint → ℝ}
    (h : ∀ y ∈ Lapse.slab r, φ y = ψ (S.prefixMap Ψ hr y)) (μ : Fin 4) :
    fderivWithin ℝ φ (Lapse.slab r) z ((S.framed Ψ).e μ z) =
      (S.initial hr).d μ ψ (S.prefixMap Ψ hr z) := by
  rw [fderivWithin_congr h (h z hz),scalar_deriv (S.prefixMap_product Ψ hr) hψ hz,
    S.prefixMap_frame Ψ hr hz]
  rfl

theorem prefixMap_conn (μ α β : Fin 4) : (Provisional.cut (S.framed Ψ) hr).conn μ α β z =
    (S.initial hr).conn μ α β (S.prefixMap Ψ hr z) := by
  rw [Provisional.cut_conn _ hr hz,S.framed_conn Ψ (slab_subset hr.2 hz),S.restrict_conn hr.1 hr.2]
  exact congrArg (S.conn μ α β) (S.prefixMap_inc Ψ hr hz).symm

theorem prefixMap_lapse : (S.framed Ψ).n z = (S.initial hr).n (S.prefixMap Ψ hr z) := by
  refine Eq.trans ?_ (S.restrict_n hr.1 hr.2 _).symm
  exact congrArg S.n (S.prefixMap_inc Ψ hr hz).symm

omit hz

/-- The four-dimensional metric of the label product is the pullback of the metric of the prefix. -/
theorem prefixMap_field : (Provisional.cut (S.framed Ψ) hr).field =
    inducedField A A₄ (S.prefixMap Ψ hr ∘ incl) (S.initial hr).g := by
  funext q
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have hz : incl q ∈ Lapse.slab r := ⟨q.1.property,mem_univ _⟩
  refine (S.prefixMap_metric Ψ hr hz (dι q v) (dι q w)).trans ?_
  exact (congrArg₂ (fun a b : E₄ => (S.initial hr).g (S.prefixMap Ψ hr (incl q)) a b)
    (map_deriv (S.prefixMap_product Ψ hr) q v) (map_deriv (S.prefixMap_product Ψ hr) q w)).symm

theorem prefixMap_etale : ProductSlab.Etale A A₄
    (S.prefixMap Ψ hr ∘ (incl : (Provisional.cut (S.framed Ψ) hr).times × E₃ → ChartPoint)) :=
  map_etale (S.prefixMap_product Ψ hr)

/-- The leaf measures of the label product are those of the prefix. -/
theorem prefixMap_leaf {t : ℝ} (ht : t ∈ Icc 0 r) : (Provisional.cut (S.framed Ψ) hr).leaf t =
    ((S.initial hr).framed (S.restrictLabels Ψ hr.1 hr.2)).leaf t := by
  have hg (x : E₃) (v w : E₃) : (S.framed Ψ).g (t,x) v w =
      ((S.initial hr).framed (S.restrictLabels Ψ hr.1 hr.2)).g (t,x) v w := by
    have h (B : Lapse.Fields S.τ) : B.metric (t,x) (0,v) (0,w) = B.g (t,x) v w := by
      rw [Lapse.Fields.metric_apply]
      ring
    have h' (B : Lapse.Fields r) : B.metric (t,x) (0,v) (0,w) = B.g (t,x) v w := by
      rw [Lapse.Fields.metric_apply]
      ring
    rw [← h,← h',S.prefixMap_metric Ψ hr ⟨ht,mem_univ _⟩]
    exact (metric_push (S.prefixMap_product Ψ hr) (e := (S.initial hr).setting.frame)
      (z := (t,x)) ⟨ht,mem_univ _⟩ _ _).symm
  refine congrArg volume.withDensity (funext fun x => congrArg (ENNReal.ofReal ∘ Real.sqrt) ?_)
  exact congrArg Matrix.det (Matrix.ext fun i j => hg x _ _)

end Curvature.Strategy.Slab
