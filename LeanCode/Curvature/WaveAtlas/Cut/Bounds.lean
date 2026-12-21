import Curvature.WaveAtlas.Cut.Geometry
import Curvature.WaveAtlas.Cut.Constants

/-!
# Full-domain bounds of the filled chart data

All multiplication estimates are applied to the original open
chart. The Euclidean entry isometries then express the bounds
directly in the Frobenius norms used for canonical wave data.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.WaveAtlas.Input

open Harmonic (X)
open Weighted (weightedNorm unweightedNorm)
open Extension.Ball.Density (D₁)
open Einstein.Filled (Datum)
open CutoffEstimates (local_all)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}
    (P : Input L A Λ M B) (C : Cutoffs L) (α : A) (i : L.Patches)

theorem weighted_fill :
    weightedNorm ⊤ 2 (-1/2) (Einstein.Filled.deviation (C.first (P.g α) i)) +
      weightedNorm ⊤ 1 (-3/2) (C.second (P.k α) i) ≤ ENNReal.ofReal (C.fillSize M) := by
  obtain ⟨hf,hk,_⟩ := P.regular_array α (L.θ_atlas i) (L.θ_target i)
  have he := CutoffEstimates.weighted (C.smooth i) (C.support i) hf hk
  obtain ⟨hh,hl⟩ := P.filled_smooth C α i
  have hd : ContDiff ℝ ∞ (Einstein.Filled.deviation (C.first (P.g α) i)) := hh.sub contDiff_const
  rw [Cut.matrix_weighted hd (C.packed_first _ _) 2 (-1/2),
    Cut.matrix_weighted hl (C.packed_second _ _) 1 (-3/2),C.ofReal_fillSize]
  exact he.trans (mul_le_mul' (C.derivativeCost_ge i _) (P.weighted_initial α i))

theorem higher_fill (j : ℕ) :
    unweightedNorm ⊤ j (D₁ (C.first (P.g α) i)) + unweightedNorm ⊤ j (C.second (P.k α) i) ≤
      ENNReal.ofReal (C.fillOrder M B j) := by
  obtain ⟨hf,hk,_⟩ := P.regular_array α (L.θ_atlas i) (L.θ_target i)
  have he := CutoffEstimates.unweighted (C.smooth i) (C.support i) hf hk j
  obtain ⟨hh,hl⟩ := P.filled_smooth C α i
  have hd : ContDiff ℝ ∞ (Einstein.Filled.deviation (C.first (P.g α) i)) := hh.sub contDiff_const
  have ha := Cut.gradient_norm hd j
  rw [C.packed_first,show D₁ (Einstein.Filled.deviation (C.first (P.g α) i)) =
    D₁ (C.first (P.g α) i) from Datum.first_deviation _] at ha
  rw [← ha,Cut.matrix_ordinary hl (C.packed_second _ _) j,C.ofReal_fillOrder]
  rw [gradient_deviation,add_assoc] at he
  refine he.trans (mul_le_mul' (C.derivativeCost_ge i _) (add_le_add ?_ ?_))
  · exact le_self_add.trans (P.weighted_initial α i)
  · exact (P.unweighted_initial α i j).trans (Cutoffs.running_ge ..)

theorem higher_mem (j : ℕ) :
    Weighted.MemSobolev ⊤ j (D₁ (C.first (P.g α) i)) ∧
      Weighted.MemSobolev ⊤ j (C.second (P.k α) i) := by
  obtain ⟨hf,hk⟩ := P.filled_smooth C α i
  have hd : ContDiff ℝ ∞ (D₁ (C.first (P.g α) i)) :=
    (contDiff_piLp 2).mpr fun _ =>
      (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const
  obtain ⟨ha,hb⟩ := ENNReal.add_lt_top.mp ((P.higher_fill C α i j).trans_lt ENNReal.ofReal_lt_top)
  exact ⟨⟨local_all hd.contDiffOn j,ha⟩,⟨local_all hk.contDiffOn j,hb⟩⟩

theorem datum_fill : Datum Λ (C.first (P.g α) i) (C.second (P.k α) i) := by
  obtain ⟨ha,hb⟩ := ENNReal.add_lt_top.mp ((P.weighted_fill C α i).trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hf,hk⟩ := P.filled_smooth C α i
  have hd : ContDiff ℝ ∞ (Einstein.Filled.deviation (C.first (P.g α) i)) := hf.sub contDiff_const
  obtain ⟨hg,hl⟩ := P.higher_mem C α i 2
  exact ⟨P.filled_patch C α i,fun x => (P.filled_point C α i x).2.1,
    ⟨local_all hd.contDiffOn 2,ha⟩,⟨local_all hk.contDiffOn 1,hb⟩,hg,hl⟩

theorem weighted_size :
    Einstein.Filled.weightedSize (C.first (P.g α) i) (C.second (P.k α) i) ≤ C.fillSize M := by
  have h := P.weighted_fill C α i
  obtain ⟨ha,hb⟩ := ENNReal.add_lt_top.mp (h.trans_lt ENNReal.ofReal_lt_top)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_add ha.ne hb.ne,ENNReal.toReal_ofReal (C.fillSize_nonneg M)] at he

theorem input_size (j : ℕ) :
    Einstein.CanonicalSlab.inputSize j (C.first (P.g α) i) (C.second (P.k α) i) ≤
      C.fillOrder M B j := by
  have h := P.higher_fill C α i j
  obtain ⟨ha,hb⟩ := ENNReal.add_lt_top.mp (h.trans_lt ENNReal.ofReal_lt_top)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_add ha.ne hb.ne,ENNReal.toReal_ofReal (C.fillOrder_nonneg M B j)] at he

end Curvature.WaveAtlas.Input
