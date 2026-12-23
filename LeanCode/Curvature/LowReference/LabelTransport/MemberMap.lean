import Curvature.LowReference.ExportTransfer.Correspondence
import Curvature.LowReference.ExportTransfer.Record
import Curvature.LowReference.LabelTransport.Pointwise
import Curvature.Recovery.AtomData.Signed
import Curvature.Recovery.Budgets.Entries
import Curvature.Terminal.WindowDensity

/-!
# The wave product of a normalized member

For Lemma `st:fd180-6:transport`. The wave theorem lives on the closed product `[0,1] × ℝ³` of a
reference product, the entries of `st:fd180-6:transport` on the spacetime of the selected product R.
If the reference product is the normalized member of R, then `q = (t,x) ↦ X(t,x)` is an étale map
from the wave product to the spacetime. It preserves the clock, the frame and the measure `dV`, and
the mixed entries `(d^W B_l)^α_β` of the two potentials agree.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.LowReference.LabelTransport

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Angular (Sphere)
open Connection.Words (composite composite_smooth)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.ExportTransfer (Member)
open LowReference.Selected (BufferNumbers SelectedProduct)
open Optical.Lapse (slab)
open Optical.Lapse.Labels (e_push map_deriv map_etale push)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Recovery.AtomData (place)
open Recovery.Budgets (ReferenceProduct)
open Strategy.NormalGraph (label_product)
open Terminal (InputChoices PreparedInput)

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₂" => Aggregation.CapInputs.hilbertModel
local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c} {p : Parameters B}
  {P : InputChoices p} {N : BufferNumbers} {D₁ : PreparedInput P}
  (R : SelectedProduct.{u} N D₁ 1) {D : ReferenceProduct 1}

/-- The point `X(t,x)` of the label `(t,x)` of the wave product. -/
def memberPoint (D : ReferenceProduct 1) (q : D.wave.full.J × X) : R.M := R.F (q.1.val,q.2)

theorem memberPoint_time (q : D.wave.full.J × X) : R.t (memberPoint R D q) = q.1.val :=
  (R.product_identities.2.1 _ q.1.property q.2).1

theorem mem_slab (q : D.wave.full.J × X) : ((q.1.val,q.2) : Bel.ChartPoint) ∈ slab 1 :=
  ⟨q.1.property,mem_univ _⟩

theorem member_product : NormalLapse.Product (V := X) A₄ R.g
    (Time.Domain.closedInterval R.positive) R.t R.F :=
  label_product R.positive R.development R.framed.smooth

theorem memberPoint_etale : ProductSlab.Etale A A₄ (memberPoint R D) :=
  map_etale (member_product R)

variable {R} (h : Member R D.framed D.entries)
include h

/-- The map of the labels carries the frame of the wave product to the frame of the slab. -/
theorem memberPoint_frame (μ : Fin 4) (q : D.wave.full.J × X) :
    mfderiv A A₄ (memberPoint R D) q ((D.wave.setting D.wave.full).e μ q) =
      R.slab.setting.e μ (memberPoint R D q) := by
  have hz := mem_slab (D := D) q
  have h₁ : Optical.NormalizedPhase.Interval.dι q ((D.wave.setting D.wave.full).e μ q) =
      D.jet.toFramed.e μ (q.1.val,q.2) := by
    have hd : mfderiv A A (D.wave.into D.wave.full) q = ContinuousLinearMap.id ℝ _ := mfderiv_id
    have hf : (D.wave.setting D.wave.full).e μ q = D.wave.frame.e μ q :=
      (DFunLike.congr_fun hd _).symm.trans (D.wave.setting_frame D.wave.full q μ)
    refine (congrArg (Optical.NormalizedPhase.Interval.dι q) hf).trans ?_
    exact Optical.Lapse.Framed.dι_e (hm := D.jet.maximal) q μ
  have h₂ : D.jet.toFramed.e μ (q.1.val,q.2) = R.product.e μ (q.1.val,q.2) :=
    (D.jet.framedProduct_labels.e μ hz).symm.trans (h.product.e μ hz)
  refine (map_deriv (member_product R) q _).trans ?_
  refine (congrArg (push A₄ R.g R.t R.F (q.1.val,q.2)) (h₁.trans h₂)).trans ?_
  exact e_push (P := member_product R) (C := R.slab.setting) hz μ

/-- The map of the labels carries the measure `dV = n dt dμ_t` to the volume of the slab. -/
theorem member_volume :
    letI : MeasurableSpace R.M := borel R.M
    (D.wave.vol D.wave.full).map (memberPoint R D) = R.slab.dM := by
  letI : MeasurableSpace R.M := borel R.M
  haveI : BorelSpace R.M := ⟨rfl⟩
  have hc : Measurable (memberPoint R D) := (memberPoint_etale R).smooth.continuous.measurable
  have H := Terminal.density_fields (d := R.development) R.framed.smooth rfl
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  refine (lintegral_map hG hc).trans ((D.wave.lintegral_vol D.wave.full (hG.comp hc)).trans ?_)
  refine Eq.trans ?_ (H.integral hG).symm
  refine Eq.trans (lintegral_congr fun r => ?_) (D.wave.full.lintegral_dt _)
  let s := Recovery.AtomData.timeOf D.framed D.wave.full r
  have hμ : D.wave.μ (D.wave.time D.wave.full r) = Terminal.initialMeasure D₁.metric := by
    refine (Recovery.AtomData.leaf_measure D.same D.wave.full r).trans
      (Eq.trans ?_ (H.label r))
    refine ExportTransfer.leafVolume_congr (D.jet.euclidean.spatial (D.framed.slab.level s))
      (R.development.product.riemannian R.development.space r) (funext fun x => ?_)
    have hg := h.product.g (mem_slab (D := D) (r,x))
    change inducedField S₃ A₂ (fun y => D.framed.point (r.val,y)) _ x =
      inducedField S₃ A₄ (fun y => R.F (r.val,y)) R.g x at hg
    have hp : (fun y => D.framed.point (r.val,y)) = D.framed.leaf s :=
      funext (D.framed.point_leaf s)
    rw [hp] at hg
    exact hg
  rw [hμ]
  refine lintegral_congr fun x => congrArg (G (R.F (r.val,x)) * ENNReal.ofReal ·) ?_
  exact (congrFun (D.same.window D.wave.full).lapse_map (r,x)).trans
    (h.product.n (mem_slab (D := D) (r,x)))

/-- The frame derivatives on the wave product are the ones on the slab. -/
theorem member_derivative {f : R.M → ℝ} (hf : SmoothScalar A₄ f) (μ : Fin 4)
    (q : D.wave.full.J × X) :
    Connection.D A ((D.wave.setting D.wave.full).e μ) (f ∘ memberPoint R D) q =
      Connection.D A₄ (R.slab.setting.e μ) f (memberPoint R D q) :=
  ((memberPoint_etale R).deriv (Coarea.scalar_contMDiff hf |>.mdifferentiable (by simp)) q _).trans
    (congrArg (mvfderiv A₄ f (memberPoint R D q)) (memberPoint_frame h μ q))

/-- The words of the spatial frame on the member and on the slab. -/
theorem member_word {f₀ : D.jet.times × X → ℝ} {f : R.M → ℝ}
    (h₀ : SmoothScalar A₂ f₀) (h₁ : SmoothScalar A₄ f)
    (he : ∀ z ∈ slab 1, f (R.F z) = f₀ (D.framed.point z)) (W : List (Fin 3)) :
    ∀ z ∈ slab 1, composite A₄ (fun i : Fin 3 => R.slab.setting.e i.succ) W f (R.F z) =
      Recovery.LapseWords.dW D.jet.euclidean W f₀ (D.framed.point z) := by
  induction W with
  | nil => exact he
  | cons i W ih =>
    intro z hz
    refine (h.forward_derivative (composite_smooth (fun i : Fin 3 =>
      D.jet.euclidean.smooth i.succ) W h₀) (composite_smooth (fun i : Fin 3 =>
        R.slab.setting.smooth i.succ) W h₁) (a := 1) (fun y hy =>
          (ih y hy).trans (one_mul _).symm) i.succ hz).trans (one_mul _)

/-- The mixed entry `(d^w B_l)^α_β` on the member and on the slab. -/
theorem member_entry {j : ℕ} (w : Fin j → Fin 3) (l : Fin 3) (α β : Fin 4) :
    Recovery.AtomData.entry D.jet.euclidean D.entries (List.ofFn w) (l,α,β) ∘
      place D.framed D.wave.full = productEntry R w l α β ∘ memberPoint R D := by
  funext q
  have h₁ : productEntry R w l α β = composite A₄ (fun i : Fin 3 => R.slab.e i.succ) (List.ofFn w)
      fun p => R.forwardPotential.B l p α β :=
    word_family (fun i => R.slab.e i.succ) w (R.forwardPotential.B l) α β
  refine Eq.symm ((congrFun h₁ _).trans ?_)
  refine member_word h (D.entries.smooth l α β) (R.forwardPotential.smooth l α β)
    (fun z hz => ?_) (List.ofFn w) _ (mem_slab q)
  exact congrFun (congrFun (h.potential z hz l).symm α) β

end Curvature.LowReference.LabelTransport
