import Curvature.Optical.Massive.Slice.Transfer

/-!
# One threshold for the two blocks and both signs

Only the graph construction fixes C. The estimates on the chart
can then shrink its threshold and enlarge the regularity constant
for each block. Intersect the two conditions before selecting any
slice or family.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice

open Sharp (Cutoff)
open Graph (Models Uniform)
open Transfer (Supply SupplyBoth)

set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η c C b K : ℝ} {D : Block W} {P : Small C₀ h η}

theorem ChartEstimate.mono {M : Models D P C} (H : ChartEstimate M b)
    (hb : b ≤ K) : ChartEstimate M K := by
  intro d S hd f
  obtain ⟨v,g,he,hw,ht,h₄,hg,hn⟩ := H S hd f
  exact ⟨v,g,he,hw,ht,h₄,hg,hn.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg f))⟩

def Bounds (C₀ C : ℝ) (D : Block W) : Prop :=
  ∃ b L : ℝ, 0 < b ∧ ∀ {h η : ℝ} (P : Small C₀ h η), η ≤ b →
    ∀ M : Models D P C, ∀ _ : Models D.extra P C, ChartEstimate M L

theorem supply (h₁ : Uniform C₀ c C D) (h₂ : Uniform C₀ c C D.extra)
    (h₃ : Bounds C₀ C D) :
    ∃ b L : ℝ, 0 < b ∧ ∀ {c' K : ℝ}, c' ≤ c → c' ≤ b → L ≤ K → Supply C₀ c' C K D := by
  obtain ⟨b,L,hb,hL⟩ := h₃
  refine ⟨b,L,hb,?_⟩
  intro c' K hc hc' hK h η P hs
  obtain ⟨M⟩ := h₁ P (hs.trans hc)
  obtain ⟨N⟩ := h₂ P (hs.trans hc)
  have he := (le_add_of_nonneg_left P.bounds.ray.1).trans (hs.trans hc')
  exact ⟨M,N,ChartEstimate.mono (hL P he M N) hK⟩

theorem both (χ : Cutoff) (hC₀ : 1 ≤ C₀)
    (h₁ : ∀ C, 1 ≤ C → Bounds C₀ C block₁) (h₂ : ∀ C, 1 ≤ C → Bounds C₀ C block₂) :
    SupplyBoth C₀ := by
  obtain ⟨c,C,hc,hle,hC,H₁,H₂,G₁,G₂⟩ := Graph.common χ hC₀
  obtain ⟨b,L,hb,hl⟩ := supply H₁ G₁ (h₁ C hC)
  obtain ⟨b',L',hb',hl'⟩ := supply H₂ G₂ (h₂ C hC)
  refine ⟨min c (min b b'),C,max 1 (max L L'),lt_min hc (lt_min hb hb'),
    (min_le_left _ _).trans hle,hC,le_max_left _ _,?_,?_⟩
  · exact hl (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      (le_max_of_le_right (le_max_left _ _))
  exact hl' (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
    (le_max_of_le_right (le_max_right _ _))

end Curvature.Optical.Massive.Slice
