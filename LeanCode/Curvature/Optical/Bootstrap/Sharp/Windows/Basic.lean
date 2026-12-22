import Curvature.Heat.Parameter
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.Compact

/-!
# Literal suprema on a moving closed interval

For step 4 of `st:a16-sharp:main`, clamp the time variable to the
two ordered endpoints. This realizes every smaller interval as the
continuous image of the same compact time set, even on the diagonal.
Each summand is bounded by the supremum on the original interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Heat.Parameter (Time)

abbrev Window (s : ℝ) := {I : Time s × Time s // I.1 ≤ I.2}

variable {s : ℝ} {S : ℝ≥0∞} {g : ℕ → Time s → ℝ≥0∞}

def diagonal (t : Time s) : Window s := ⟨(t,t),le_rfl⟩

def full (hs : 0 ≤ s) : Window s :=
  ⟨(⟨0,left_mem_Icc.mpr hs⟩,⟨s,right_mem_Icc.mpr hs⟩),hs⟩

def windowSupremum (f : Time s → ℝ≥0∞) (I : Window s) :=
  ⨆ t ∈ Icc I.val.1 I.val.2, f t

def windowSum (g : ℕ → Time s → ℝ≥0∞) (I : Window s) :=
  ∑' j, windowSupremum (g j) I

theorem windowSupremum_le (f : Time s → ℝ≥0∞) (I : Window s) :
    windowSupremum f I ≤ ⨆ t, f t :=
  iSup₂_le fun t _ => le_iSup f t

theorem windowSum_le (g : ℕ → Time s → ℝ≥0∞) (I : Window s) :
    windowSum g I ≤ ∑' j, ⨆ t, g j t :=
  ENNReal.tsum_le_tsum fun j => windowSupremum_le (g j) I

theorem windowSum_diagonal (g : ℕ → Time s → ℝ≥0∞) (t : Time s) :
    windowSum g (diagonal t) = ∑' j, g j t := by
  simp [windowSum,windowSupremum,diagonal]

theorem windowSum_full (g : ℕ → Time s → ℝ≥0∞) (hs : 0 ≤ s) :
    windowSum g (full hs) = ∑' j, ⨆ t, g j t := by
  refine tsum_congr fun j => le_antisymm (windowSupremum_le (g j) _) ?_
  exact iSup_le fun t => le_iSup₂_of_le t t.property le_rfl

theorem windowSupremum_continuous {f : Time s → ℝ≥0∞} (hf : Continuous f) :
    Continuous (windowSupremum f) := by
  let F (I : Window s) (t : Time s) := f (max I.val.1 (min t I.val.2))
  have hc : Continuous (Function.uncurry F) := by
    change Continuous fun z : Window s × Time s => f (max z.1.val.1 (min z.2 z.1.val.2))
    exact hf.comp (by fun_prop)
  refine (isCompact_univ.continuous_sSup (f := F) hc).congr ?_
  intro I
  rw [sSup_image]
  refine le_antisymm (iSup₂_le fun t _ => ?_) (iSup₂_le fun t ht => ?_)
  · exact le_iSup₂_of_le (max I.val.1 (min t I.val.2))
      ⟨le_max_left _ _,max_le I.property (min_le_right _ _)⟩ le_rfl
  · exact le_iSup₂_of_le t (mem_univ _) (le_of_eq
      (congrArg f (by rw [min_eq_left ht.2,max_eq_right ht.1])).symm)

structure WindowControl (g : ℕ → Time s → ℝ≥0∞) (S : ℝ≥0∞) : Prop where
  blocks : ∀ j, Continuous (g j)
  total : (∑' j, ⨆ t, g j t) = S
  finite : S < ⊤

namespace WindowControl

variable (h : WindowControl g S)

include h

theorem le (I : Window s) : windowSum g I ≤ S := (windowSum_le _ _).trans_eq h.total

theorem lt_top (I : Window s) : windowSum g I < ⊤ := (h.le I).trans_lt h.finite

theorem whole (hs : 0 ≤ s) : windowSum g (full hs) = S :=
  (windowSum_full g hs).trans h.total

theorem continuous_real : Continuous (fun I => (windowSum g I).toReal) := by
  let b := fun j => ⨆ t, g j t
  have hb : (∑' j, b j) ≠ ⊤ := (h.total.trans_lt h.finite).ne
  have hne (j : ℕ) : b j ≠ ⊤ := ne_top_of_le_ne_top hb (ENNReal.le_tsum (f := b) j)
  have he (j : ℕ) (I : Window s) : windowSupremum (g j) I ≠ ⊤ :=
    ne_top_of_le_ne_top (hne j) (windowSupremum_le _ _)
  have hc (j : ℕ) : Continuous (fun I => (windowSupremum (g j) I).toReal) :=
    ENNReal.continuousOn_toReal.comp_continuous (windowSupremum_continuous (h.blocks j)) (he j)
  have hh := continuous_tsum hc (ENNReal.summable_toReal hb) (fun j I => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (hne j) (windowSupremum_le _ _))
  exact hh.congr fun I => (ENNReal.tsum_toReal_eq (fun j => he j I)).symm

theorem continuous : Continuous (windowSum g) :=
  (ENNReal.continuous_ofReal.comp h.continuous_real).congr
    fun I => ENNReal.ofReal_toReal (h.lt_top I).ne

end WindowControl
end Curvature.Optical.Bootstrap.SharpEstimate
