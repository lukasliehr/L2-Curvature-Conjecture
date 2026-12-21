import Curvature.Geometry.ThreeCurvature
import Curvature.DivCurl.Notation.Geometry

/-!
# Curvature in a spatial orthonormal frame

For `lem:divcurl:weyl` evaluate the three-dimensional identity on
the given frame. Both adjacent signs and the trace are for the
convention of `st:weighted-divcurl:notation`.
-/

open Module Set
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.DivCurl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hd : finrank ℝ E = 3) {p : M}

include hd

theorem weyl (b : Frame hg p) (i j k l : Spatial) :
    curvature hg b i j k l =
      delta i k * ricci hg b j l - delta i l * ricci hg b j k -
      delta j k * ricci hg b i l + delta j l * ricci hg b i k -
      hg.scalar p / 2 * (delta i k * delta j l - delta i l * delta j k) := by
  have he (a c) : g p (b.val a) (b.val c) = delta a c := b.property _ _
  rw [curvature,hg.three_curvature hd,he,he,he,he]
  simp only [ricci,Matrix.of_apply]
  ring

theorem curvature_model (b : Frame hg p) : curvature hg b = spatialModel (ricci hg b) := by
  funext i j k l
  rw [weyl hg hd b,(traces hg b).2,spatialModel]
  ring

end Curvature.DivCurl
