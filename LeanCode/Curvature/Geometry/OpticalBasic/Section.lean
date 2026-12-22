import Curvature.Geometry.OpticalBasic.Levels

/-!
# Smooth embedded sections and their tangent spaces

Part (2) of `st:geometry:optical-basic`. The time level belongs to
the open interval subtype. The free coordinates have dimension m−2.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

open Coarea

local notation "Y" => EuclideanSpace ℝ (Fin (finrank ℝ (ℝ × E) - 2))
local notation "R" => EuclideanSpace ℝ (Fin 2)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem section_eq (t : I) (c : ℝ) :
    f.sectionAt t c = {x | x ∈ U ∧ familyMap f.levels x = (WithLp.toLp 2 ![t.val,c] : R)} := by
  ext x
  change x ∈ U ∧ x.1 = t ∧ f.u x = c ↔ x ∈ U ∧ _
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨ht,hc⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · exact congrArg Subtype.val ht
    · exact hc
  intro h
  exact ⟨Subtype.ext (congrArg (fun z : R => z 0) h),congrArg (fun z : R => z 1) h⟩

theorem section_chart (hp : p ∈ U) :
    ∃ B : AdaptedChart U (familyMap f.levels) (levelSplit (ℝ × E) (k := 2) f.dimension),
      p ∈ B.chart.source :=
  family_adapted f.dimension f.isOpen f.smooth_levels f.independent hp

theorem section_tangent (t : I) (c : ℝ) :
    ∃ h : IsEmbeddedSlice (V := ℝ × E) R Y (f.sectionAt t c),
      letI := h.charted
      ∀ p : f.sectionAt t c, LinearMap.range
        (mfderiv 𝓘(ℝ,Y) A (Subtype.val : f.sectionAt t c → I × M) p).toLinearMap =
        (f.screen.fibre p.val).plane := by
  rw [f.section_eq]
  let z : R := WithLp.toLp 2 ![t.val,c]
  let h := family_embedded f.dimension f.isOpen f.smooth_levels f.independent z
  refine ⟨h,?_⟩
  letI := h.charted
  intro p
  exact (family_tangent f.dimension f.isOpen f.smooth_levels f.independent z p).trans
    (f.screen_ker p.property.1).symm

end Curvature.Optical.Phase
