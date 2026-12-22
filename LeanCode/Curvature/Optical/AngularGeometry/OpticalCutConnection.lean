import Curvature.Optical.AngularGeometry.CutConnection
import Curvature.Optical.AngularGeometry.ScreenNorm

/-!
# The section connection of an optical cut

`st:fm114-1:metric-projection` applied to the cuts of a positive optical function. On screen
directions `Π D_X Y` is the Levi-Civita connection of the metric induced on the cut. The statement
includes the cuts in the time caps.
-/

open Set Manifold IsManifold Filter Module Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Slab (side)
open CutLevel (Plane)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A} {t : ℝ}
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]

/-- The screen projection is the orthogonal projection to the screen plane. -/
theorem proj_unique (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {Y V : ℝ × E} (hV : V ∈ P.plane p θ)
    (h : ∀ W ∈ P.plane p θ, D.metric p Y W = D.metric p V W) : P.proj p θ Y = V := by
  have hL := P.laws hp hθ
  refine hL.ext fun Z => ?_
  have hZ : P.proj p θ Z ∈ P.plane p θ := (P.plane_proj hp hθ).mpr (hL.proj_proj Z)
  calc D.metric p (P.proj p θ Y) Z = D.metric p Y (P.proj p θ Z) := proj_pair hp hθ Y Z
    _ = D.metric p V (P.proj p θ Z) := h _ hZ
    _ = D.metric p (P.proj p θ V) Z :=
        (proj_pair hp hθ V Z).symm
    _ = D.metric p V Z := by rw [(P.plane_proj hp hθ).mp hV]

/-- On the cuts `{u(t,·,θ) = c}` the projected derivative `Π D_X Y` in tangent directions is the
Levi-Civita connection of the induced metric, at every time of the slab. -/
theorem optical_cut_connection (ht : t ∈ J.carrier) (hθ : θ ∈ O) (c : ℝ) :
    ∃ h : IsEmbeddedSlice (V := E) ℝ Plane (P.cut t θ c),
      letI := h.charted
      letI := h.manifold
      let ι : P.cut t θ c → M := Subtype.val
      ∃ hg : IsRiemannian 𝓘(ℝ,Plane) (inducedField 𝓘(ℝ,Plane) 𝓘(ℝ,E) ι (D.h t)),
        ∀ (q : P.cut t θ c) (Y : ∀ q : P.cut t θ c, TangentSpace 𝓘(ℝ,Plane) q),
          MDifferentiableAt 𝓘(ℝ,Plane) (𝓘(ℝ,Plane)).tangent (T% Y) q →
          ∀ Z : ℝ × M → ℝ × E, DifferentiableWithinAt ℝ (rep (chartAt E (ι q)) Z)
            (side J.carrier E) (t,chartAt E (ι q) (ι q)) →
            (∀ᶠ q' in 𝓝 q, Z (t,ι q') = (0,mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,E) ι q' (Y q'))) →
            ∀ u : TangentSpace 𝓘(ℝ,Plane) q,
              P.proj (t,ι q) θ (D.cov (t,ι q) Z (0,mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,E) ι q u)) =
                (0,mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,E) ι q
                  (hg.toSmoothMetric.vectorDerivative Y q u)) := by
  obtain ⟨h,hT⟩ := P.cut_tangent ht hθ c
  letI := h.charted
  letI := h.manifold
  refine ⟨h,?_⟩
  obtain ⟨hg,hc⟩ := D.cut_connection (I := 𝓘(ℝ,Plane)) ht h.inclusion_smooth
    h.inclusion_injective_deriv
  refine ⟨hg,fun q Y hY Z hZ he u => P.proj_unique (p := (t,q.val)) ht hθ ?_ ?_⟩
  · exact ((hT q _).2).mp (((hT q _).1).mp ⟨_,rfl⟩)
  · rintro ⟨a,w⟩ hw
    have ha : a = 0 := ((P.plane_iff (p := (t,q.val)) ht hθ).mp hw).1
    subst ha
    obtain ⟨w,rfl⟩ := ((hT q w).1).mpr (((hT q w).2).mpr hw)
    exact hc q Y hY Z hZ he u w

end Curvature.Optical.AngularGeometry.PositivePhase
