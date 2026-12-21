import Curvature.Graph.Intrinsic.Embedding.Labels
import Curvature.Graph.FirstJets.Pointwise
import Curvature.Graph.Ordered.Geometry.Chart

/-!
# Ellipticity on the enlarged label domains

For `st:a15-induced:persistence`, the graph differential in product
coordinates yields the same quadratic form as in the first-jet
bound. Every chart is used in the original spatial labels.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Graph.Intrinsic.Geometry
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working extended)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]

def Control {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    (S : Selection p E) (g : BilinearField I Y) (K : ℝ) : Prop :=
  ∀ i, ∀ x ∈ extended S i, ∀ v : X,
    K⁻¹ * ‖v‖^2 ≤ Atlas.coefficients (label S i) g x v v ∧
      Atlas.coefficients (label S i) g x v v ≤ K * ‖v‖^2

open WaveAtlas (Input)
open WaveAtlas.Construction (Plan Output)
open FirstJets (gramBound graphForm baseMetric ν)
open scoped Curvature.NormalFoliation
local notation "A₄" => 𝓘(ℝ,ℝ × X)
variable [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {n : ℕ} {L : Layout Y r R n}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A)
    {J : TopologicalSpace.Opens ℝ} {f : J × Y → Z.params.interval}
    (h : Clock.Ordered X f) (s : J)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem one_le_gram (Z : Plan L Λ M) : 1 ≤ gramBound Z.c.C Z.c.a := by
  have he : 1 ≤ Real.exp (Z.c.C * Z.c.a) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans Z.c.C_ge) Z.c.a_pos.le)
  unfold gramBound FirstJets.A₀
  linarith [one_le_mul_of_one_le_of_one_le Z.c.C_ge he]

include h in
theorem label_formula (i : Strip.Index Z) {y : Y} (hy : y ∈ (label Z.selection i).source)
    (v : TangentSpace I y) :
    let c := label Z.selection i
    let z := ((f (s,y)).val,c y)
    let w := Atlas.differential (Labels.label_atlas Z.selection i) hy v
    inducedField I A₄ (graph f s) (O.collar α).d.metric y v v =
      graphForm (baseMetric O α i z) (ν O α i z) (fderiv ℝ (Intrinsic.read f s c) (c y)) w w :=
  Ordered.graph_metric_chart (O.collar α).d ((slice_smooth h s).of_le (by simp))
    (Labels.label_atlas Z.selection i) hy v v

variable
    (ht : ∀ y, (f (s,y)).val ∈ Strip.times Z)
    (hp : ∀ i, ∀ x ∈ extended Z.selection i,
      ‖fderiv ℝ (Intrinsic.read f s (label Z.selection i)) x‖ ≤ FirstJets.slope Z.c.C Z.c.a)

include h ht hp

theorem control :
    Control Z.selection (inducedField I A₄ (graph f s) (O.collar α).d.metric)
      (gramBound Z.c.C Z.c.a) := by
  intro i x hx v
  let c := label Z.selection i
  have hc := Labels.label_atlas Z.selection i
  obtain ⟨y,hy,rfl⟩ := c.surjOn (Labels.extended_target Z.selection i hx)
  rw [Atlas.coefficients_apply hc hy,label_formula O α h s i hy]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact ((FirstJets.product_bounds O α i (ht y) hx).form_bounds (hp i _ hx) v).2

theorem comparison (y : Y) (v : TangentSpace I y) :
    let H := (O.collar α).d.h (f (s,y)) y v v
    let G := inducedField I A₄ (graph f s) (O.collar α).d.metric y v v
    (3/4:ℝ) * H ≤ G ∧ G ≤ H := by
  obtain ⟨i,hy,hx⟩ := mem_iUnion.mp ((Labels.cover Z.selection).symm.subset (mem_univ y))
  have hz := Labels.working_sub Z.selection i hx
  let c := label Z.selection i
  let t := (f (s,y)).val
  let z := (t,c y)
  let w := Atlas.differential (Labels.label_atlas Z.selection i) hy v
  have he : baseMetric O α i z w w = (O.collar α).d.h (f (s,y)) y v v := by
    unfold z t w c baseMetric NormalFoliation.Data.spatialIn
    rw [Atlas.coefficients_apply (Labels.label_atlas Z.selection i) hy,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hl := ((FirstJets.product_bounds O α i (ht y) hz).form_bounds (hp i _ hz) w).1
  dsimp only
  rw [label_formula O α h s i hy,← he]
  refine ⟨hl,?_⟩
  rw [FirstJets.graphForm_apply,← sq]
  exact sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end Curvature.Graph.Intrinsic.Geometry
