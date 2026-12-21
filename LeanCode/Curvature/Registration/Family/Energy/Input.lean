import Curvature.Registration.Family.Energy.Graph
import Curvature.Registration.Family.Geometry.Transport

/-!
# Graph input on the reference manifold

For `st:fm195-2:strip-energy`, push forward the normal and every graph
column through the reference coordinates. The actual scalar restriction
is differentiated in the graph labels. The equalities use the full open
graph and allow infinite L² norms.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (column)
open ScalarRegion.Energy (rootSize)
open Energy (graphForm graphGradient)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {x : X}

def graphPoint (x : X) := I.cap.R.Y (I.cut.graph x)

def graphUnit (x : X) : TangentSpace L (I.graphPoint x) :=
  I.cap.R.frame (I.cut.h x) x (I.cut.T₀ x)

theorem graph_velocity (hx : x ∈ I.cut.B) (v : X) :
    mfderiv S L I.graphPoint x v =
      I.cap.R.frame (I.cut.h x) x (column (fderiv ℝ I.cut.h x) v) :=
  I.cap.R.graph_D ((I.cut.smoothh.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
    (by simp)) (fun _ hy => I.cut_sub (I.cut.graph_sub hy)) (isOpen_ball.mem_nhds hx) v

theorem graph_metric (hx : x ∈ I.cut.B) (v w : X) :
    graphForm I.cut x v w = I.cap.R.g (I.graphPoint x)
      (mfderiv S L I.graphPoint x v) (mfderiv S L I.graphPoint x w) := by
  rw [I.graph_velocity hx,I.graph_velocity hx]
  rfl

theorem graph_normal (hx : x ∈ I.cut.B) :
    I.cap.R.g (I.graphPoint x) (I.graphUnit x) (I.graphUnit x) = -1 ∧
    I.cap.R.g (I.graphPoint x) (I.graphUnit x) (I.cap.R.T (I.graphPoint x)) < 0 ∧
    ∀ v, I.cap.R.g (I.graphPoint x) (I.graphUnit x) (mfderiv S L I.graphPoint x v) = 0 := by
  refine ⟨I.cut.graph_unit x hx,?_,fun v => ?_⟩
  · have hh := I.cut.graph_future x hx
    change I.cap.R.coordMetric (I.cut.graph x) (I.cut.T₀ x) (I.cap.R.coordT (I.cut.graph x)) < 0 at hh
    rw [I.cap.R.coordMetric_apply,I.cap.R.coordT_push (I.cut_sub (I.cut.graph_sub hx))] at hh
    exact hh
  · rw [I.graph_velocity hx]
    exact I.cut.graph_ortho x hx v

variable {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)

def graphGrad (m : ι) (x : X) :=
  (graphForm I.cut x).inverse (fderiv ℝ (z m ∘ I.graphPoint) x)

def inputNorm :=
  rootSize I.cut.graphVolume (fun x => ∑ m, (z m (I.graphPoint x)) ^ 2) +
  rootSize I.cut.graphVolume (fun x => ∑ m,
    graphForm I.cut x (I.graphGrad z m x) (I.graphGrad z m x)) +
  rootSize I.cut.graphVolume (fun x => ∑ m,
    (mvfderiv L (z m) (I.graphPoint x) (I.graphUnit x)) ^ 2)

theorem input_norm : (I.field z hz).fullI = I.inputNorm z := by
  rw [Energy.full_graph_input,inputNorm]
  refine congrArg₂ (· + · : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) rfl ?_
  have hs : ∀ᵐ x ∂I.cut.graphVolume, x ∈ I.cut.B :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := volume) isOpen_ball.measurableSet)
  apply eLpNorm_congr_ae
  filter_upwards [hs] with x hx
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (I.d_eq z hz i (Or.inr ⟨x,hx,rfl⟩) (I.cut.T₀ x)))

end Curvature.Registration.Family.Base
