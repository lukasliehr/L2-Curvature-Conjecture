import Curvature.Optical.Negative.ScreenFrame.Connection
import Curvature.Optical.Negative.ScreenFrame.Oriented

/-!
# Section connection and an oriented frame at an optical point

Lemma 75.40 (`st:fd109-2:screen-frame`). The CutLevel convention is
u = −U, so the real section with U = u₀ has level label −u₀.
`projected_connection_along` identifies its intrinsic Levi-Civita
derivative on all tangent fields and `projected_connection` gives
the ambient extension rule. The frame in `screen_frame_at` cancels
the projected derivative in all four spacetime directions.
-/

open Filter Module Set IsManifold Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation
open CutLevel (Plane)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O)

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "P" => 𝓘(ℝ,Plane)

/-- Spatial and spacetime descriptions of a section at a real clock value. -/
theorem section_surface (t₀ u₀ : ℝ)
    (hne : {q ∈ O | q.1.val = t₀ ∧ f.U q = u₀}.Nonempty) :
    ∃ t : I, t.val = t₀ ∧
      (fun x => (t,x)) '' (f.cutLevel t).level (-u₀) =
        {q ∈ O | q.1.val = t₀ ∧ f.U q = u₀} ∧
      ∃ h : IsEmbeddedSlice (V := ℝ × E) Plane Plane {q ∈ O | q.1.val = t₀ ∧ f.U q = u₀},
        letI := h.charted
        ∀ q : {q ∈ O | q.1.val = t₀ ∧ f.U q = u₀}, LinearMap.range
          (mfderiv P A (Subtype.val : {q ∈ O | q.1.val = t₀ ∧ f.U q = u₀} → I × M) q).toLinearMap =
          (f.screen.fibre q.val).plane := by
  obtain ⟨p,_,ht,_⟩ := hne
  subst t₀
  have he : f.phase.sectionAt p.1 (-u₀) = {q ∈ O | q.1.val = p.1.val ∧ f.U q = u₀} := by
    rw [f.section_eq]
    ext q
    exact and_congr_right fun _ => and_congr_left fun _ => Subtype.ext_iff
  refine ⟨p.1,rfl,(f.cutLevel_eq p.1 (-u₀)).trans he,?_⟩
  have hh := f.phase.section_tangent p.1 (-u₀)
  rw [f.dimension_four,he] at hh
  exact hh

theorem screen_metric {W : Set (I × M)} (ho : IsOpen W) (hw : W ⊆ O)
    {Y Z : TangentField (ℝ × E) (I × M)} (hY : (f.screen.restrict ho hw).IsVector Y)
    (hZ : (f.screen.restrict ho hw).IsVector Z)
    {p : I × M} (hp : p ∈ W) (X : TangentField (ℝ × E) (I × M)) :
    act X (fun q => a.metric q (Y q) (Z q)) p =
      a.metric p (f.screen.vectorDerivative X Y p) (Z p) +
      a.metric p (Y p) (f.screen.vectorDerivative X Z p) :=
  (f.screen.restrict ho hw).vector_pair hY hZ hp X

theorem section_levi_civita (t : I) (v : ℝ) :
    letI := ((f.cutLevel t).embedded v).charted
    letI := ((f.cutLevel t).embedded v).manifold
    ∀ W : Set ((f.cutLevel t).level v), IsOpen W →
      IsLeviCivitaOn ((f.cutLevel t).connection (v := v)) ((f.cutLevel t).γ v) W := by
  letI := ((f.cutLevel t).embedded v).charted
  letI := ((f.cutLevel t).embedded v).manifold
  exact fun _ hW => ((f.cutLevel t).riemannian v).toSmoothMetric.isLeviCivitaOn hW

end Curvature.Optical.Negative
