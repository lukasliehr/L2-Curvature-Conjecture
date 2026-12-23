import Curvature.ProductSlab.Completed.CapTrace.Trace
import Curvature.Atoms.Sheet.SameRange
import Curvature.Strichartz.FixedFace.Annular

/-!
# One signed annular trace on a framed maximal slab

Lemma `st:wave:cap-trace`. The initial leaf of a framed maximal slab carries Cartesian labels, for
instance those of a normal product `[0,S] × ℝ³`. The leaf volume is `√(det g) dx` in the labels,
hence the norms of (I1) and (I2) are those of the traces in the labels, and both hypotheses hold
with the constant `(2π)^{3/2}C`. For the product data of the fixed faces the traces belong to the
classes needed for the completed evolution.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.CapTrace

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open FixedFace (WaveData energyOne energyTwo initial jointPhase)
open Harmonic (X)
open Optical.NormalizedPhase.Interval
open Parabolic.Graph (Field)
open ProductSlab (Data Framed capFactor)
open Restart.Completed (Energy HomOne leafVolume)
open RicciCoordinates (field)
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold Atoms.FramedSlab.countable

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,Space)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

universe w

section Slab

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {G : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A₄ G} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab G J t a b o)

/-- The norms of a leaf in arbitrary Cartesian labels, with the volume `√(det g) dx`. -/
theorem leaf_norm {s : J} {j : Space → M} (L : Connection.Level A₄ S₃ t s j)
    {F : Type*} [NormedAddCommGroup F] (p : ℝ≥0∞) (Q : M → F) :
    leafNorm h p s Q = eLpNorm (Q ∘ j) p (leafVolume (leafForm G j)) := by
  have hs := h.slab.slab.smooth s
  have hr : range (inclusion J t s) = range j := by
    rw [L.full]
    exact Subtype.range_coe
  have hj := h.setting.spatial L
  obtain ⟨e,h₁,h₂⟩ := Atoms.exists_isometry b₃ hs L.smooth (h.slab.slab.embedding s) L.embedding
    (h.slab.slab.immersion s) L.injective hr (h.slab.slab.slice_metric s) hj
  have h₃ : leafVolume (leafForm G j) = hj.toSmoothMetric.volumeMeasure b₃ := by
    have hd : (fun x => ENNReal.ofReal (Restart.Completed.density (leafForm G j x))) =
        fun x => ENNReal.ofReal (CoordinateDensity.density (d := 3) (inducedField S₃ A₄ j G) x) :=
      funext fun x => congrArg ENNReal.ofReal (CoordinateDensity.density_eq (d := 3) hj x).symm
    rw [leafVolume,hd]
    exact (CoordinateDensity.volume_eq (d := 3) hj).symm
  rw [h₃,← h₂.map_eq]
  refine Eq.trans ?_ (e.toHomeomorph.measurableEmbedding.eLpNorm_map_measure (g := Q ∘ j)).symm
  exact congrArg (fun f => eLpNorm f p (h.slab.volume s)) (funext fun x =>
    congrArg Q (congrFun h₁ x).symm)

variable {j : Space → M} (L : Connection.Level A₄ S₃ t a j) {σ : ℝ} {u : M × Sphere → ℝ}
    (U : Phase A₄ G t σ u) {g : Field} (hg : leafForm G j = field g) {c : ℝ≥0}
    (hy : ∀ f, Annular f → ∃ y : Energy, CapBounded g σ (capPhase u j) f c y)
include L U hg hy

/-- **Lemma** `st:wave:cap-trace`. The initial leaf `t = a` of a framed maximal slab has Cartesian
labels j, g is the matrix of the initial metric, u is a phase of sign σ and `p(x,ω) = u(j(x),ω)`.
For every class f the pair `y_f` belongs to `Ḣ¹(dx) × L²(dx)`, with energies at most `C‖λf‖₂` and
extended second norms at most `C‖λ²f‖₂`. Then the traces `(v,w)` of `(S_σf,TS_σf)` are
`(2π)^{3/2}y_f` pointwise and as classes, they belong to the spaces of `TraceClasses`, and (I1),
(I2) hold at `(2π)^{3/2}C`. -/
theorem cap_trace :
    (∀ f, Annular f →
      let v := wave u f ∘ j
      let w := partialD h.setting (wave u f) 0 ∘ j
      (v = capFactor • position (capPhase u j) f ∧
        w = capFactor • velocity g σ (capPhase u j) f) ∧
      (∃ y : Energy, (y.fst.value : Space → ℂ) =ᵐ[volume] v ∧ (y.snd : Space → ℂ) =ᵐ[volume] w) ∧
      TraceClasses v w) ∧
    Inputs.I1 h u (capConstant c) ∧ Inputs.I2 h u (capConstant c) := by
  choose Y hY using hy
  have key (f) (hf : Annular f) := level_trace h.setting L hg U.smooth
    (fun x => U.equation h.slab.slab (j x)) hf (hY f hf)
  have L' : Connection.Level A₄ S₃ t (⟨a,initial_mem h⟩ : J) j := L
  refine ⟨fun f hf => ⟨(key f hf).1,⟨_,(key f hf).2.1⟩,(key f hf).2.2.1⟩,fun f hf => ?_,
    fun f hf => ?_⟩
  · refine Eq.trans_le ?_ (key f hf).2.2.2.1
    rw [Inputs.firstData,leaf_norm h L',leaf_norm h L']
    exact leafOne_eq h.setting L hg (wave_parts U.smooth hf)
  · refine Eq.trans_le ?_ (key f hf).2.2.2.2
    rw [Inputs.secondData,leaf_norm h L',leaf_norm h L']
    exact leafTwo_eq h.setting L hg (wave_parts U.smooth hf)

end Slab

section Product

variable {S : ℝ} (D : Framed S)

/-- The induced metric of a slice of the product in the coordinates x. -/
theorem slice_form (r : D.full.J) : leafForm (D.metric D.full) (slice r) = D.form D.full r :=
  congrArg (CoordinateDensity.form (d := 3)) (D.slice_metric D.full r)

theorem slice_norm {F : Type*} [NormedAddCommGroup F] (p : ℝ≥0∞) (Q : D.full.J × Space → F)
    (r : D.full.J) : D.norm D.full p Q r =
      eLpNorm (Q ∘ slice r) p (leafVolume (leafForm (D.metric D.full) (slice r))) := by
  rw [slice_form,D.volume_form]
  rfl

end Product

/-- Lemma `st:wave:cap-trace` on the product of the wave data. The metric at time zero has the
matrix g and `p(x,ω) = u_σ(0,x,ω)`. The first conclusion contains the classes of the traces needed
for the completed evolution, the last two are (I1) and (I2) at `(2π)^{3/2}C`. -/
theorem product_trace {S : ℝ} {D : Data S} {Λ K ε m η : ℝ} (hW : WaveData D Λ K ε m η) (σ : Sign)
    {g : Field} (hg : D.form D.full (initial D.toFramed) = field g) {c : ℝ≥0}
    (hy : ∀ f, Annular f → ∃ y : Energy,
      CapBounded g σ.val (capPhase (jointPhase D σ) (slice (initial D.toFramed))) f c y)
    {f : Space → ℂ} (hf : Annular f) :
    let Φ := wave (jointPhase D σ) f
    let v := fun x => Φ (initial D.toFramed,x)
    let w := fun x => partialD (D.setting D.full) Φ 0 (initial D.toFramed,x)
    let p := capPhase (jointPhase D σ) (slice (initial D.toFramed))
    (v = capFactor • position p f ∧ w = capFactor • velocity g σ.val p f) ∧
    (∃ y : Energy, (y.fst.value : Space → ℂ) =ᵐ[volume] v ∧ (y.snd : Space → ℂ) =ᵐ[volume] w) ∧
    TraceClasses v w ∧
    energyOne D.toFramed D.full Φ (initial D.toFramed) ≤
      capConstant c * spectralNorm (radialPower 1 f) ∧
    energyTwo D.toFramed D.full Φ (initial D.toFramed) ≤
      capConstant c * spectralNorm (radialPower 2 f) := by
  intro Φ v w p
  obtain ⟨y,hy⟩ := hy f hf
  have L := ProductSlab.slice_level (J := D.full.J) (initial D.toFramed)
  have hg' : leafForm (D.metric D.full) (slice (initial D.toFramed)) = field g :=
    (slice_form D.toFramed _).trans hg
  have hu := (hW.phase σ).smooth
  have hp := wave_parts hu hf
  have key := level_trace (D.setting D.full) L hg' hu
    (fun x => (hW.phase σ).equation (D.slab D.full) (slice (initial D.toFramed) x)) hf hy
  refine ⟨key.1,⟨_,key.2.1⟩,key.2.2.1,?_,?_⟩
  · refine Eq.trans_le ?_ key.2.2.2.1
    rw [energyOne,slice_norm,slice_norm]
    exact leafOne_eq (D.setting D.full) L hg' hp
  · refine Eq.trans_le ?_ key.2.2.2.2
    rw [energyTwo,slice_norm,slice_norm]
    exact leafTwo_eq (D.setting D.full) L hg' hp

end Curvature.Strichartz.CapTrace
