import Curvature.Initial.GluedLeaves.Rotation

/-!
# Joint Borel dependence of the glued chart and inverse

Strict monotonicity of the vertical phase identifies each height
sublevel set with a sublevel test on the original phase. This
also treats the seams between compact rotation patches.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GluedLeaves
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope vertical horizontal)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open SelectedCutoff (cost cost_nonneg)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open GlobalHeight (height Y inverse)
open RicciCoordinates (form)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {L C ε : ℝ} {w : Sphere} {x : Ambient} {g : Field} {u : Seed}

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

def slice (u : Seed) (w : Sphere) (x : Ambient) := u (x,w)

def Borel (u : Seed) (B : Frame) : Prop :=
  (@Measurable Sphere Matrix3 _ (borel Matrix3) B.Q) ∧
  Measurable (fun z : Sphere × Label => height (B.Q z.1) (slice u z.1) z.2) ∧
  Measurable (fun z : Sphere × Label => Y (B.Q z.1) (slice u z.1) z.2) ∧
  Measurable (fun z : Sphere × Ambient => inverse (B.Q z.1) (slice u z.1) z.2)

private theorem action :
    Continuous (fun z : Matrix3 × Ambient => euclideanOperator z.1 z.2) := by
  refine (show ContDiff ℝ ∞ (fun z : Matrix3 × Ambient => euclideanOperator z.1 z.2) from
    (contDiff_piLp 2).mpr ?_).continuous
  intro i
  change ContDiff ℝ ∞ (fun z : Matrix3 × Ambient => ∑ j, z.1 i j * z.2 j)
  exact ContDiff.sum fun j _ =>
    ((RicciCoordinates.coord i j).contDiff.comp contDiff_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd)

local instance : MeasurableSpace Matrix3 := _root_.borel Matrix3
local instance : BorelSpace Matrix3 := ⟨rfl⟩

private theorem threshold_test {M : Matrix3} {f : Ambient → ℝ} (h : GlobalHeight.Data M f C)
    (z : Label) (r : ℝ) :
    height M f z < r ↔ z.1 < GlobalHeight.V M f z.2 r := by
  have he := (h.strict z.2).lt_iff_lt (a := height M f z) (b := r)
  rw [h.level] at he
  exact he.symm

private theorem measurable_V (B : Frame) (hq : Measurable B.Q) (hu : Continuous u) (r : ℝ) :
    Measurable (fun z : Sphere × Label => GlobalHeight.V (B.Q z.1) (slice u z.1) z.2.2 r) := by
  have hm : Measurable (fun z : Sphere × Label => B.Q z.1) := hq.comp measurable_fst
  have hp : Measurable (fun z : Sphere × Label => point z.2.2 r) :=
    pointMap.continuous.measurable.comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_const)
  exact hu.measurable.comp ((action.measurable.comp (hm.prodMk hp)).prodMk measurable_fst)

attribute [local irreducible] GlobalHeight.height

private theorem measurable_height (B : Frame) (hq : Measurable B.Q) (hu : Continuous u)
    (h : ∀ w, GlobalHeight.Data (B.Q w) (slice u w) C) :
    Measurable (fun z : Sphere × Label => height (B.Q z.1) (slice u z.1) z.2) := by
  apply measurable_of_Iio
  intro r
  have he : (fun z : Sphere × Label => height (B.Q z.1) (slice u z.1) z.2) ⁻¹' Iio r =
      {z : Sphere × Label | z.2.1 < GlobalHeight.V (B.Q z.1) (slice u z.1) z.2.2 r} := by
    exact Set.ext fun z => threshold_test (h z.1) z.2 r
  rw [he]
  have hs : Measurable (fun z : Sphere × Label => z.2.1) := measurable_fst.comp measurable_snd
  exact measurableSet_lt hs (measurable_V B hq hu r)

private theorem measurable_Y (B : Frame) (hq : Measurable B.Q)
    (hh : Measurable (fun z : Sphere × Label => height (B.Q z.1) (slice u z.1) z.2)) :
    Measurable (fun z : Sphere × Label => Y (B.Q z.1) (slice u z.1) z.2) := by
  have hm : Measurable (fun z : Sphere × Label => B.Q z.1) := hq.comp measurable_fst
  have hs : Measurable (fun z : Sphere × Label =>
      point z.2.2 (height (B.Q z.1) (slice u z.1) z.2)) :=
    pointMap.continuous.measurable.comp ((measurable_snd.comp measurable_snd).prodMk hh)
  have hh := action.measurable.comp (hm.prodMk hs)
  simpa only [Y, Function.comp_def] using hh

private theorem measurable_inverse (B : Frame) (hq : Measurable B.Q) (hu : Continuous u) :
    Measurable (fun z : Sphere × Ambient => inverse (B.Q z.1) (slice u z.1) z.2) := by
  have ht : Measurable (fun z : Sphere × Ambient => (B.Q z.1)ᵀ) :=
    (show Continuous (fun Q : Matrix3 => Qᵀ) from continuous_id.matrix_transpose).measurable.comp
      (hq.comp measurable_fst)
  have he : Measurable (fun z : Sphere × Ambient => EntireGraph.foot (B.Q z.1) z.2) :=
    by simpa only [EntireGraph.foot,Function.comp_def] using
      horizontal.continuous.measurable.comp (action.measurable.comp (ht.prodMk measurable_snd))
  have hs : Measurable (fun z : Sphere × Ambient => u (z.2,z.1)) :=
    hu.measurable.comp (measurable_snd.prodMk measurable_fst)
  simpa only [inverse,slice,Function.comp_def] using hs.prodMk he

theorem borel_maps (B : Frame) (hq : Measurable B.Q) (hu : Continuous u)
    (h : ∀ w, GlobalHeight.Data (B.Q w) (slice u w) C) :
    Borel u B := by
  have hh := measurable_height B hq hu h
  exact ⟨hq,hh,measurable_Y B hq hh,measurable_inverse B hq hu⟩

end Curvature.Initial.GluedLeaves
