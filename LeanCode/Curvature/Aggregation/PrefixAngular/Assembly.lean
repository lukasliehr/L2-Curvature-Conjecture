import Curvature.Aggregation.PrefixAngular.Common
import Curvature.Aggregation.PrefixAngular.Original
import Curvature.Optical.Buffer.Assembly.Input

/-!
# The input of the angular assembly on a selected prefix

For `st:fd147-3:angular`. The common buffer with `u_-`, the graph labels with the maximal lapse and
the broad record at `(K_o,Λ_g,S,C_bη,η)` on the product of a datum of `D₀` form one input of
`st:fm115-2:assembly-input` at the actual cap size `a`. The choices of the assembly have the
exterior witnesses, the seed and the profiles of the prefix, so `R_* = R` and `ι = χ₀`. Their seed
bound is any number above the seed bound of the common buffer.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.Buffer (AssemblyChoices AssemblyInput PreparedBuffer)
open Optical.FixedFace (turn)
open Optical.NormalData (Seed Sign plus minus)
open Optical.NormalizedPhase (AngularBasis)
open PrefixData
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The seed bound of a prepared buffer can be enlarged. -/
def raiseSeed {P : Optical.Buffer.Preparation p} {S h η I₀ I₁ : ℝ} (B : PreparedBuffer P S h η I₀)
    (h₁ : I₀ ≤ I₁) : PreparedBuffer P S h η I₁ :=
  { B with
    aligned := ⟨B.aligned.nonneg.trans h₁,B.aligned.frame,fun x =>
      (B.aligned.seed x).trans (ENNReal.ofReal_le_ofReal h₁)⟩ }

/-- The assembly input belongs to the datum of `D₀`. Its buffer is the product with the phases `u_-`
and `u_+`, the adapted frame and the cap of the datum, without a rough set. The broad record has the
same product, frame and phases, and its charts are the angular labels of `D₀`. The graphs are the
graph labels of `D₀`, which start from the projection bases of the prefix. -/
structure IsAssembled {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} (D : Domain C X) {P : AssemblyChoices p} {h : ℝ}
    (I : AssemblyInput P X.S h X.record.q.η X.record.capSize) : Prop where
  slab : I.buffer.toOpticalSlab = (D.uniform.buffer minus).toOpticalSlab
  increasing : ∀ q, I.buffer.u q = X.T.u minus q
  partner : I.buffer.plus = X.T.u plus
  frame : ∀ i q, I.buffer.frame.E i q = (X.record.datum.framed.e i.succ q).2
  cap : I.buffer.cap = X.record.datum.input
  smooth : I.buffer.rough = ∅
  framed : I.broad.slab.toFramed = X.record.datum.framed
  phases : I.broad.u = X.T.u
  charts : ∀ (σ : Sign) {θ : Sphere} (b : AngularBasis θ), ∀ t ∈ Icc 0 X.S, ∀ q : FaceLabels,
    (I.broad.chart σ b).Φ t q = D.labels.angular σ θ t (q.1,turn b (D.labels.round σ θ) q.2)
  labels : ∀ (σ : Sign) (θ : Sphere), (I.graph.branch σ θ).x = (D.labels.graphChart σ θ).X ∧
    ∀ i, (I.graph.branch σ θ).axes.a i = X.plane σ θ i

section Datum
variable {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C.toBaseChoices μ ε}
    {D : Domain C X}

/-- The value `u_+(0,x,ω) = -U₀(x,-ω)` of the decreasing phase for the seed of the prefix. -/
theorem cap_seed_plus (D : Domain C X) (x : Space) (θ : Sphere) : X.T.u plus (0,x,θ) =
    -C.buffer.seed.U X.record.datum.input X.record.datum.threshold
      Initial.StripSelection.Frame.standard (x,-θ) := by
  have h := X.initial.2 0 (zero_time X.T) x (-θ)
  rw [neg_neg] at h
  rw [← cap_seed D x (-θ),h,neg_neg]

/-- **One assembly input.** The parameters P have the exterior witnesses and the seed of the prefix
and a seed bound at least `C_seed`. If the optical and the broad estimates hold with these
parameters and η is within the thresholds of the buffer, the records of the datum form one input at
the broad size `C_bη`, the upper size η and the actual cap size. -/
theorem exists_assembled {P : AssemblyChoices p} (hP : P.toExteriorChoices = C.ext)
    (hs : P.seed = C.low.choices.seed) (hI : C.seed.C ≤ P.I₀) {CA : ℝ} {k : RecordConstants}
    (E : OriginalEstimates P CA k X D) {a : Seed}
    (H : AngularEstimates D.uniform a (C.opticalCost CA * X.record.q.η))
    (h₀ : C.opticalCost CA * X.record.q.η ∈ Icc (0:ℝ) (1/1000))
    (hη : X.record.q.η ≤ min 1 C.ηext) (hc : X.record.capSize ≤ C.seed.threshold) :
    ∃ I : AssemblyInput P X.S (C.opticalCost CA * X.record.q.η) X.record.q.η X.record.capSize,
      IsAssembled D I := by
  obtain ⟨⟨⟨⟨E₀,s₀⟩,I₀,K₀,hK₀,Cc,hCc⟩,Ko,ho,Ks,hKs⟩,q₁,q₂,q₃,q₄,q₅,q₆⟩ := P
  obtain rfl : E₀ = C.ext := hP
  obtain rfl : s₀ = C.low.choices.seed := hs
  obtain ⟨-,⟨G⟩,hL,hT,-,hS⟩ := E
  have hv : X.record.datum.input.d.η.toReal = X.record.capSize :=
    X.record.capSize_le.2.2.2 X.record.datum.s
  have hF := G.framed
  exact ⟨{
    time := X.numbers.1
    size := (X.record.q.sizes X.record.unit).η_mem
    chart := h₀
    buffer := raiseSeed (preparedBuffer D h₀ H hη hc) hI
    capSize := hT.1
    lapse_pos := hL.positive
    lapse_decay := hL.decay
    lapse_equation := hL.equation
    graph := G.graph
    broad := G.broad
    product := ⟨fun q _ => congrArg (fun F : Lapse.Framed X.S => F.product.n q) hF,fun t _ =>
      congrArg (fun F : Lapse.Framed X.S => F.product.h t) hF⟩
    frame := fun t ht x i => (congrArg (fun F : Lapse.Framed X.S => F.e i (t,x)) hF).trans
      (commonFrame_vec X.record.datum.framed (p := (t,x)) ht i).symm
    orientation := G.orientation
    phases := fun t _ x θ => ⟨(congrFun (congrFun G.phases minus) (t,x,θ)).trans
      (buffer_phase (uniform D) (t,x,θ)).symm,congrFun (congrFun G.phases plus) (t,x,θ)⟩
    seed := fun x θ => (G.seed x θ).trans (cap_seed_plus D x θ)
    angularCaps := fun θ z b e he => G.directional minus b z he
    capValue := hv
    optical := hv ▸ hT.2
    sharpRay := hS.1.2.trans (min_le_right _ _)
    sharpData := hS.2
    coulomb := (congrArg (fun F : Lapse.Framed X.S => F.Coulomb) hF).mpr
      X.record.datum.geometry.coulomb },rfl,buffer_phase (uniform D),rfl,fun _ _ => rfl,rfl,rfl,hF,
    G.phases,G.charts,G.labels⟩

end Datum
end Curvature.Aggregation.PrefixAngular
