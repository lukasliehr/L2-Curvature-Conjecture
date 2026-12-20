import Curvature.Geometry.Bracket
import Curvature.Geometry.Riemannian

/-!
# Atlas compatibility and bracket calculus

Remark 10.1 (`st:geometry:background`). The order assumptions on the
manifolds and the sections are kept separate. The minimum orders in the
bracket API specialize to the given finite real orders.
-/

open Filter Set IsManifold VectorField
open scoped ContDiff Manifold

namespace Curvature.GeometryBackground

variable {E F G H H' H'' M N P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace H M] [ChartedSpace H' N] [ChartedSpace H'' P]

theorem manifold_chain {f : M → N} {g : N → P} {p : M}
    (hf : MDifferentiableAt I J f p) (hg : MDifferentiableAt J K g (f p)) :
    mfderiv I K (g ∘ f) p = (mfderiv J K g (f p)).comp (mfderiv I J f p) :=
  mfderiv_comp _ hg hf

theorem compatible {n : ℕ∞ω} {e e' : OpenPartialHomeomorph M H}
    (h : e ∈ maximalAtlas I n M) (h' : e' ∈ maximalAtlas I n M) :
    e.symm ≫ₕ e' ∈ contDiffGroupoid n I := compatible_of_mem_maximalAtlas h h'

theorem tangent_change [IsManifold I 1 M] (i j : atlas H M) (p : M) :
    (tangentBundleCore I M).coordChange i j p =
      fderivWithin ℝ (j.val.extend I ∘ (i.val.extend I).symm)
        (range I) (i.val.extend I p) :=
  tangentBundleCore_coordChange I M i j p

theorem tangent_regular {n : ℕ∞ω} [IsManifold I (n + 1) M] :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    (tangentBundleCore I M).IsContMDiff I n :=
  tangentBundleCore.isContMDiff

theorem model_bracket (X Y : E → E) (p : E) :
    mlieBracket 𝓘(ℝ, E) X Y p = fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p) := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin,
    lieBracketWithin_univ, lieBracket_eq]

variable [CompleteSpace E]

theorem bracket_pullback [IsManifold I 2 M] [IsManifold J 2 N]
    {f : M → N} {X Y : ∀ p : N, TangentSpace J p} {p : M}
    (hx : MDifferentiableAt J J.tangent (T% X) (f p))
    (hy : MDifferentiableAt J J.tangent (T% Y) (f p))
    (hf : ContMDiffAt I J 2 f p) :
    mpullback I J f (mlieBracket J X Y) p =
      mlieBracket I (mpullback I J f X) (mpullback I J f Y) p := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  haveI : IsManifold J (minSmoothness ℝ 2) N := by rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  exact mpullback_mlieBracket hx hy hf (by simp)

variable [IsManifold I 3 M] {X Y Z : ∀ p : M, TangentSpace I p}

theorem jacobi_at {p : M}
    (hx : ContMDiffAt I I.tangent 2 (T% X) p) (hy : ContMDiffAt I I.tangent 2 (T% Y) p)
    (hz : ContMDiffAt I I.tangent 2 (T% Z) p) :
    mlieBracket I X (mlieBracket I Y Z) p =
      mlieBracket I (mlieBracket I X Y) Z p + mlieBracket I Y (mlieBracket I X Z) p := by
  haveI : IsManifold I (minSmoothness ℝ 3) M := by rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  apply leibniz_identity_mlieBracket_apply <;> simp only [minSmoothness_of_isRCLikeNormedField] <;> assumption

theorem jacobi (hx : ContMDiff I I.tangent 2 (T% X)) (hy : ContMDiff I I.tangent 2 (T% Y))
    (hz : ContMDiff I I.tangent 2 (T% Z)) :
    mlieBracket I X (mlieBracket I Y Z) =
      mlieBracket I (mlieBracket I X Y) Z + mlieBracket I Y (mlieBracket I X Z) :=
  funext fun p => jacobi_at (hx p) (hy p) (hz p)

end Curvature.GeometryBackground
