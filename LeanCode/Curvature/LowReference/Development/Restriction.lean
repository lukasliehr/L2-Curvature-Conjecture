import Curvature.LowReference.Development.Basic
import Curvature.LowReference.Development.FramedCut
import Curvature.NormalRecord.Potential
import Curvature.Strategy.Bootstrap.Arrays

/-!
# Restriction of a selected product

Definition `st:low-reference:development`, item 3. For `0 < s ≤ a` the restriction of a selected
product to `[0,s]` in the original labels is again selected, with the same numbers. Its slab is the
restriction of the slab, so the leaves and their tensors are unchanged. The framed cover, the
coefficient bounds, the phases with their charts and the potential restrict, and the values and
norms at time zero are the same.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected

open Angular (Sphere)
open Coulomb.TimeRecord (Prefix)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Restart.GraphSlab (interval)
open Strategy (Pair Slab)
open Temporal (Leaf)
open Terminal (ChartComparison FramedDevelopment InputChoices PreparedInput spatialFrame)
open TimeCut (Cut restricted)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

/-- The initial sum of a prefix is the initial sum of the slab. -/
theorem initialSum_restrict (S : Slab.{u}) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)
    {B : Fin 3 × Pair → S.M → ℝ} (hB : ∀ b, SmoothScalar A₄ (B b)) :
    initialSum (S.restrict h₀ hs) (fun b => B b ∘ S.inc h₀ hs) = initialSum S B := by
  have hz : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,h₀.le⟩
  have key {κ : Type} [Fintype κ] (q : ℝ≥0∞) (U : κ → S.M → ℝ)
      (V : κ → (S.restrict h₀ hs).M → ℝ) (h : ∀ i, V i = U i ∘ S.inc h₀ hs) :
      (S.restrict h₀ hs).slice q ((S.restrict h₀ hs).len V) 0 = S.slice q (S.len U) 0 := by
    rw [show V = fun i => U i ∘ S.inc h₀ hs from funext h,Slab.restrict_len]
    exact Slab.restrict_slice h₀ hs q _ hz
  have eA : (S.restrict h₀ hs).A = fun i => S.A i ∘ S.inc h₀ hs := funext (S.restrict_A h₀ hs)
  have eA₀ : (S.restrict h₀ hs).A₀ = fun i => S.A₀ i ∘ S.inc h₀ hs :=
    funext (S.restrict_A₀ h₀ hs)
  have grad {κ : Type} {U : κ → S.M → ℝ} {V : κ → (S.restrict h₀ hs).M → ℝ}
      (hU : ∀ i, SmoothScalar A₄ (U i)) (h : V = fun i => U i ∘ S.inc h₀ hs) :
      (S.restrict h₀ hs).grad V = fun i => S.grad U i ∘ S.inc h₀ hs := by
    rw [h]
    exact funext (Slab.restrict_grad h₀ hs hU)
  have time {κ : Type} {U : κ → S.M → ℝ} {V : κ → (S.restrict h₀ hs).M → ℝ}
      (hU : ∀ i, SmoothScalar A₄ (U i)) (h : V = fun i => U i ∘ S.inc h₀ hs) :
      (S.restrict h₀ hs).time V = fun i => S.time U i ∘ S.inc h₀ hs := by
    rw [h]
    exact funext (Slab.restrict_time h₀ hs hU)
  have g₀ := grad S.A₀_smooth eA₀
  have gB := grad hB (V := fun b => B b ∘ S.inc h₀ hs) rfl
  unfold initialSum
  rw [key 2 S.R _ (S.restrict_R h₀ hs),key 2 S.A _ (congrFun eA),
    key 2 (S.grad S.A) _ (congrFun (grad S.A_smooth eA)),
    key 2 (S.time S.A) _ (congrFun (time S.A_smooth eA)),key 4 S.A₀ _ (congrFun eA₀),
    key 2 (S.grad S.A₀) _ (congrFun g₀),key 3 (S.grad S.A₀) _ (congrFun g₀),
    key (3/2) (S.grad (S.grad S.A₀)) _ (congrFun (grad (Slab.grad_smooth S.A₀_smooth) g₀)),
    key 2 (S.grad B) _ (congrFun gB),
    key 2 (S.grad (S.grad B)) _ (congrFun (grad (Slab.grad_smooth hB) gB)),
    key 2 (S.grad (S.time B)) _ (congrFun (grad (Slab.time_smooth hB) (time hB rfl)))]

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)
    {s : ℝ} (h₀ : 0 < s) (hs : s ≤ a)

/-- **Definition** `st:low-reference:development`, item 3. The restriction of a selected product to
`[0,s]`, `0 < s ≤ a`, in the original labels, with the same input and numbers. -/
def restrict : SelectedProduct.{u} N D s :=
  let hK := cut_carrier R.positive h₀ hs
  let C := TimeCut.restrict R.development.space (K := (interval h₀).toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := R.t) (K := (interval h₀).toDomain)
    (J := (interval R.positive).toDomain) hK
  letI := TimeCut.leafManifold (t := R.t) (K := (interval h₀).toDomain)
    (J := (interval R.positive).toDomain) hK
  have q := labels_prefix R.framed h₀ hs
  { admitted := R.admitted
    M := Cut R.t (interval h₀).toDomain
    positive := h₀
    g := C.metric R.g
    t := restricted R.t (interval h₀).toDomain
    ι := R.development.cutInitial (interval h₀)
    F := R.development.product.restrict (K := (interval h₀).toDomain) hK
    development := R.development.restrict (K := interval h₀) hK
    framed := framedCut R.framed h₀ hs
    coefficients := R.coefficients.imp fun _ => Exists.imp fun _ => crossing_cut R.framed h₀ hs
    phases := phasePrefix q R.phases
    comparison := R.comparison.imp fun _ h => comparisonPrefix q h
    B := fun b => R.B b ∘ R.slab.inc h₀ hs
    potential := NormalRecord.restrict_potential R.potential h₀ hs
    start_frame := fun j x => (congrArg Prod.snd (q.e j.succ
      (show ((0:ℝ),x) ∈ Optical.Lapse.slab s from ⟨left_mem_Icc.mpr h₀.le,mem_univ _⟩))).trans
        (R.start_frame j x)
    start_phase := R.start_phase
    data := fun ε hε h => by
      obtain ⟨hc,hd⟩ := R.data ε hε h
      have hc' : ConnectedSpace ((R.slab.restrict h₀ hs).Leaf (R.slab.restrict h₀ hs).zero) :=
        (R.slab.label h₀ hs).symm.surjective.connectedSpace (R.slab.label h₀ hs).symm.continuous
      exact ⟨hc',Reduction.SmallData.of_isometry (D := (R.slab.restrict h₀ hs).datum _ hc')
        (D' := R.slab.datum R.slab.zero hc) (R.slab.label h₀ hs)
        (R.slab.leaf_metric h₀ hs (R.slab.restrict h₀ hs).zero)
        (R.slab.leaf_second h₀ hs (R.slab.restrict h₀ hs).zero) hd⟩
    initial := (initialSum_restrict R.slab h₀ hs R.potential.smooth).trans_le R.initial }

/-- The slab of the restriction is the restriction of the slab. -/
theorem restrict_slab : (R.restrict h₀ hs).slab = R.slab.restrict h₀ hs := rfl

/-- In the original labels the lapse, the metric and the frame are unchanged. -/
theorem restrict_prefix : Prefix R.product (R.restrict h₀ hs).product :=
  labels_prefix R.framed h₀ hs

end SelectedProduct

end Curvature.LowReference.Selected
