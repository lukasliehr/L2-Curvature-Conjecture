import Curvature.Extension.Classical.Notation
import Curvature.WaveAtlas.Spatial.Translation

/-!
# Extended weighted sums of classical derivatives

Definition `st:fd039-1:weighted-sum`. For smooth arrays the classical
Cartesian formula agrees term by term with the existing weak-derivative
sum norm. The resulting membership condition is independent of the
choice of representative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Atoms
open Weighted (X JetIndex degree vol)
open Extension.Classical (classicalPartial sumNorm termNorm term)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def weightedSum (j : ℕ) (δ : ℝ) (f : X → E) : ℝ≥0∞ :=
  ∑ α : JetIndex j, eLpNorm (fun z => (1 + ‖z‖) ^ (-δ - 3/2 + (degree α.val : ℝ)) •
    classicalPartial α.val f z) 2 volume

variable [FiniteDimensional ℝ E] {f g : X → E}

theorem weightedSum_eq (hf : ContDiff ℝ ∞ f) (j : ℕ) (δ : ℝ) :
    weightedSum j δ f = sumNorm ⊤ j δ f := by
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [termNorm,Weighted.vol_top]
  refine eLpNorm_congr_ae ?_
  have h := WaveAtlas.Spatial.derivative_formula (V := ⊤) hf.contDiffOn α.val
  rw [Weighted.vol_top] at h
  filter_upwards [h] with z hz
  rw [term,hz,Extension.Classical.multiplier,Extension.Classical.p,Weighted.exponent,
    classicalPartial,show -δ - 3/2 + (degree α.val : ℝ) = (degree α.val : ℝ) - δ - 3/2 by ring]

theorem weightedSum_finite (hf : ContDiff ℝ ∞ f) (j : ℕ) (δ : ℝ) :
    weightedSum j δ f < ⊤ ↔ Extension.Classical.Mem ⊤ j δ f := by
  have hl : Weighted.LocalSobolev ⊤ j f := Weighted.classical_localSobolev
    (hf.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
  rw [weightedSum_eq hf,Extension.Classical.Mem,and_iff_right hl]
  obtain ⟨hl,hu⟩ := Extension.Classical.sum_comparison ⊤ j δ f
  exact ⟨fun h => hl.trans_lt h,fun h => hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

theorem weightedSum_class (hf : ContDiff ℝ ∞ f) (he : f =ᵐ[volume] g) (j : ℕ) (δ : ℝ) :
    weightedSum j δ f < ⊤ ↔ Weighted.MemWeighted ⊤ j δ g := by
  rw [weightedSum_finite hf,Extension.Classical.mem_iff]
  have hh : f =ᵐ[vol ⊤] g := by rwa [Weighted.vol_top]
  exact ⟨fun h => h.congr hh,fun h => h.congr hh.symm⟩

end Curvature.Atoms
