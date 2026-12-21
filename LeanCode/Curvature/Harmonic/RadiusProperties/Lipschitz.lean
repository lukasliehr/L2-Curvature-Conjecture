import Curvature.Harmonic.Restriction

/-!
# Changes of centre for the harmonic radius

Item (1) of `sc:harmonic:radius-properties`. Restrict every admissible
chart before taking the supremum. Distances between different components
give a trivial upper bound, including for the truncated radius.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace X M]
    [IsManifold I ∞ M] {g : BilinearField I M}
    (hg : IsRiemannian I g) (ε : ℝ) {p q : M}

theorem radius_le_add_edist (p q : M) :
    radius hg ε p ≤ radius hg ε q + hg.edist p q := by
  refine iSup_le fun r => iSup_le fun χ => iSup_le fun h => ?_
  rcases le_or_gt (ENNReal.ofReal r) (hg.edist p q) with hd | hd
  · exact hd.trans (le_add_left le_rfl)
  have hfin := (hd.trans ENNReal.ofReal_lt_top).ne
  have hr := sub_pos.mpr ((ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hd)
  have hi := radius_ge hg (restriction h hd hr le_rfl)
  refine le_trans (le_of_eq ?_) (add_le_add_left hi (hg.edist p q))
  conv_rhs => rhs; rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_add hr.le ENNReal.toReal_nonneg, sub_add_cancel]

theorem radius_top_iff (hd : hg.edist p q ≠ ⊤) :
    radius hg ε p = ⊤ ↔ radius hg ε q = ⊤ := by
  have h₁ := radius_le_add_edist hg ε p q
  have h₂ := radius_le_add_edist hg ε q p
  rw [hg.edist_comm q p] at h₂
  constructor
  · intro hp
    by_contra hq
    exact (ENNReal.add_ne_top.mpr ⟨hq,hd⟩) (top_le_iff.mp (hp ▸ h₁))
  · intro hq
    by_contra hp
    exact (ENNReal.add_ne_top.mpr ⟨hp,hd⟩) (top_le_iff.mp (hq ▸ h₂))

private theorem abs_le_of_add {a b d : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h₁ : a ≤ b + d) (h₂ : b ≤ a + d) :
    ENNReal.ofReal |a.toReal - b.toReal| ≤ d := by
  rcases eq_or_ne d ⊤ with rfl | hd
  · exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hd, abs_sub_le_iff]
  have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb,hd⟩) h₁
  have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha,hd⟩) h₂
  rw [ENNReal.toReal_add hb hd] at h₁'
  rw [ENNReal.toReal_add ha hd] at h₂'
  constructor <;> linarith

theorem radius_abs_le (hp : radius hg ε p ≠ ⊤) (hq : radius hg ε q ≠ ⊤) :
    ENNReal.ofReal |(radius hg ε p).toReal - (radius hg ε q).toReal| ≤ hg.edist p q :=
  abs_le_of_add hp hq (radius_le_add_edist hg ε p q)
    (by rw [hg.edist_comm]; exact radius_le_add_edist hg ε q p)

theorem radius_min_one_abs_le (p q : M) :
    ENNReal.ofReal |(min (radius hg ε p) 1).toReal - (min (radius hg ε q) 1).toReal| ≤
      hg.edist p q := by
  have ha (p : M) : min (radius hg ε p) 1 ≠ ⊤ :=
    ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have h (p q : M) : min (radius hg ε p) 1 ≤ min (radius hg ε q) 1 + hg.edist p q := by
    rcases le_total (radius hg ε q) 1 with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (radius_le_add_edist hg ε p q)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_add_right le_rfl)
  exact abs_le_of_add (ha p) (ha q) (h p q) (by rw [hg.edist_comm]; exact h q p)

end Curvature.Harmonic
