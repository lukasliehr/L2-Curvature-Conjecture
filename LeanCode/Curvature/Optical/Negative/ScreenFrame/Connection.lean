import Curvature.Optical.Negative.ScreenFrame.Embedding

/-!
# The projected derivative on a cut is its Levi-Civita connection

For `st:fd109-2:screen-frame` and the open case of
`st:ff098-1:restriction`, use the actual spacetime derivative along
the cut. Two applications of the hypersurface splitting remove its
time-normal and spatial-normal components when paired with a cut
tangent. All smooth cut fields are allowed. The extension version
works with any ambient representative agreeing locally on the cut.
-/

open Filter Module Set IsManifold Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation
open Hypersurface (derivativeAlong)
open Hypersurface.Embedded (lifted)
open CutLevel (Plane)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (t : I) {v : ℝ} (q : (f.cutLevel t).level v)

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "P" => 𝓘(ℝ,Plane)

def cutMap (q : ((f.cutLevel t).level v)) : I × M := (t,q.val)

theorem cutMap_smooth (v : ℝ) :
    letI := ((f.cutLevel t).embedded v).charted
    ContMDiff P A ∞ (f.cutMap t (v := v)) := by
  letI := ((f.cutLevel t).embedded v).charted
  exact (leaf_smooth t).comp ((f.cutLevel t).embedded v).inclusion_smooth

theorem cutMap_derivative (w : (f.cutLevel t).tangent q) :
    letI := ((f.cutLevel t).embedded v).charted
    mfderiv P A (f.cutMap t) q w = ((f.cutLift t q).e w).val := by
  letI := ((f.cutLevel t).embedded v).charted
  change mfderiv P A ((fun y : M => (t,y)) ∘ (Subtype.val : ((f.cutLevel t).level v) → M)) q w = _
  rw [mfderiv_comp_apply _ ((leaf_smooth t).mdifferentiable (by simp) _)
    (((f.cutLevel t).embedded v).inclusion_smooth.mdifferentiable (by simp) q)]
  rfl

/-- Differentiate the lifted vector directly along the inclusion,
using the spacetime connection on its tangent-space values. -/
def cutDerivative (X Y : (f.cutLevel t).TangentField v) (q : ((f.cutLevel t).level v)) : TangentSpace A (t,q.val) :=
  letI := ((f.cutLevel t).embedded v).charted
  derivativeAlong P A a.smooth (f.cutMap t)
    (fun r => ((f.cutLift t r).e (Y r)).val) q (X q)

theorem cutDerivative_extension {Y' : TangentField (ℝ × E) (I × M)}
    (X Y : (f.cutLevel t).TangentField v)
    (hd : MDifferentiableAt A (A).tangent (T% Y') (t,q.val))
    (he : ∀ᶠ r in 𝓝 q, ((f.cutLift t r).e (Y r)).val = Y' (t,r.val)) :
    f.cutDerivative t X Y q =
      a.smooth.vectorDerivative Y' (t,q.val) ((f.cutLift t q).e (X q)).val := by
  letI := ((f.cutLevel t).embedded v).charted
  letI := ((f.cutLevel t).embedded v).manifold
  have hh := Hypersurface.derivativeAlong_extension
    (Y := fun r => ((f.cutLift t r).e (Y r)).val) (Z := Y') a.smooth
    ((f.cutMap_smooth t v).mdifferentiable (by simp) q) hd he (X q)
  exact hh.trans (congrArg (a.smooth.vectorDerivative Y' (t,q.val)) (f.cutMap_derivative t q (X q)))

theorem cutDerivative_pair :
    letI := ((f.cutLevel t).embedded v).charted
    letI := ((f.cutLevel t).embedded v).manifold
    ∀ Y : TangentField Plane ((f.cutLevel t).level v), ContMDiffAt P (P).tangent ∞ (T% Y) q →
    ∀ (X : (f.cutLevel t).TangentField v) (w : (f.cutLevel t).tangent q),
      a.metric (t,q.val) (f.cutDerivative t X Y q) ((f.cutLift t q).e w).val =
        (f.cutLevel t).γ v q ((f.cutLevel t).connection X Y q) w := by
  letI := ((f.cutLevel t).embedded v).charted
  letI := ((f.cutLevel t).embedded v).manifold
  intro Y hY X w
  obtain ⟨Z,hZ,eZ⟩ := (f.cutLevel t).extension q Y hY
  obtain ⟨Z',hZ',eZ'⟩ := ScreenEmbedding.extend (a.embedded t) (Y := Z) hZ
  have he : ∀ᶠ r in 𝓝 q, ((f.cutLift t r).e (Y r)).val = Z' (t,r.val) := by
    filter_upwards [eZ,continuous_subtype_val.continuousAt.eventually eZ'] with r hr hs
    change mfderiv S A (fun x : M => (t,x)) r.val ((f.cutLevel t).inclusion r (Y r)) = _
    rw [hr]
    exact hs
  rw [f.cutDerivative_extension t q X Y (hZ'.mdifferentiableAt (by simp)) he]
  exact (ScreenEmbedding.pair_metric (a.embedded t) (a.riemannian t t.property).toSmoothMetric
    (a.leaf_metric t) hZ (hZ'.mdifferentiableAt (by simp)) eZ'
    ((f.cutLevel t).inclusion q (X q)) ((f.cutLevel t).inclusion q w)).trans
      ((f.cutLevel t).connection_pair q Y hY Z (hZ.mdifferentiableAt (by simp)) eZ X w)

theorem projected_connection_along :
    letI := ((f.cutLevel t).embedded v).charted
    letI := ((f.cutLevel t).embedded v).manifold
    ∀ Y : TangentField Plane ((f.cutLevel t).level v), ContMDiffAt P (P).tangent ∞ (T% Y) q →
    ∀ X : (f.cutLevel t).TangentField v, ((f.cutLift t q).e ((f.cutLevel t).connection X Y q)).val =
      (f.screen.fibre (t,q.val)).proj (f.cutDerivative t X Y q) := by
  letI := ((f.cutLevel t).embedded v).charted
  letI := ((f.cutLevel t).embedded v).manifold
  intro Y hY X
  let L := f.cutLift t q
  obtain ⟨b,hb⟩ := (L.range _).mpr (L.valid.proj_mem (f.cutDerivative t X Y q))
  have he : b = (f.cutLevel t).connection X Y q := by
    apply ((f.cutLevel t).riemannian v).nondegenerate q
    ext w
    rw [← L.metric,Screen.gamma_apply,hb,Screen.proj_pair]
    exact f.cutDerivative_pair t q Y hY X w
  rw [← he]
  exact hb

theorem projected_connection :
    letI := ((f.cutLevel t).embedded v).charted
    letI := ((f.cutLevel t).embedded v).manifold
    ∀ Y : TangentField Plane ((f.cutLevel t).level v), ContMDiffAt P (P).tangent ∞ (T% Y) q →
    ∀ Y' : TangentField (ℝ × E) (I × M),
      MDifferentiableAt A (A).tangent (T% Y') (t,q.val) →
      (∀ᶠ r in 𝓝 q, ((f.cutLift t r).e (Y r)).val = Y' (t,r.val)) →
      ∀ X : (f.cutLevel t).TangentField v, ((f.cutLift t q).e ((f.cutLevel t).connection X Y q)).val =
        (f.screen.fibre (t,q.val)).proj
          (a.smooth.vectorDerivative Y' (t,q.val) ((f.cutLift t q).e (X q)).val) := by
  letI := ((f.cutLevel t).embedded v).charted
  letI := ((f.cutLevel t).embedded v).manifold
  intro Y hY Y' hd he X
  rw [f.projected_connection_along t q Y hY X,f.cutDerivative_extension t q X Y hd he]

end Curvature.Optical.Negative
