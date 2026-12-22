import Curvature.Optical.Massive.Graph.Inversion
import Curvature.Optical.Massive.Graph.Perturbation
import Curvature.Optical.Massive.Rows

/-!
# One threshold for all massive blocks

For `st:fd110-1:graph`, choose the perturbation bound before taking
any slice. A maximum over the two blocks and their differentiated
versions gives one smallness assumption for every operator, order
and sign.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (Cutoff)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η c C K : ℝ} {D : Block W} {P : Small C₀ h η}

theorem Inputs.mono {a : ℝ} {ha : a = 0 ∨ a = -(1/2)} (I : Inputs D P K ha)
    (hK : K ≤ C) : Inputs D P C ha := by
  constructor
  · obtain ⟨T,ht,he⟩ := I.perturbation
    exact ⟨T,ht.trans (mul_le_mul_of_nonneg_right hK
      (add_nonneg P.bounds.ray.1 P.bounds.size.1)),he⟩
  · intro i
    obtain ⟨G,hg,he⟩ := I.gradient i
    exact ⟨G,hg.trans hK,he⟩

def Uniform (C₀ c C : ℝ) (D : Block W) : Prop :=
  ∀ {h η : ℝ} (P : Small C₀ h η), h + η ≤ c → Nonempty (Models D P C)

theorem Uniform.slice (H : Uniform C₀ c C D) (hc : c ≤ (2*C₀)⁻¹)
    (P : Slice C₀ h η) (hs : h+η ≤ c) :
    Nonempty (Models D (⟨P,hs.trans hc⟩ : Small C₀ h η) C) := H _ hs

private theorem from_bound (hd : D.Clifford) (hC : 1 ≤ C) (hK : K ≤ C)
    (I : ∀ {h η : ℝ} (P : Small C₀ h η) {a : ℝ} (ha : a = 0 ∨ a = -(1/2)), Inputs D P K ha) :
    Uniform C₀ (min (2*C₀)⁻¹ ((1/2)/C)) C D := by
  intro h η P hs
  have he : C * (h+η) ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le hC)).mp (le_min_iff.mp hs).2
  exact models hd he (fun ha => (I P ha).mono hK)

theorem common (cut : Cutoff) (hC₀ : 1 ≤ C₀) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧
      Uniform C₀ c C block₁ ∧ Uniform C₀ c C block₂ ∧
      Uniform C₀ c C block₁.extra ∧ Uniform C₀ c C block₂.extra := by
  obtain ⟨k₁,h₁,i₁⟩ := Perturbation.estimate cut block₁ hC₀
  obtain ⟨k₂,_,i₂⟩ := Perturbation.estimate cut block₂ hC₀
  obtain ⟨k₃,_,i₃⟩ := Perturbation.estimate cut block₁.extra hC₀
  obtain ⟨k₄,_,i₄⟩ := Perturbation.estimate cut block₂.extra hC₀
  let C := max (max k₁ k₂) (max k₃ k₄)
  have e₁ : k₁ ≤ C := le_max_of_le_left (le_max_left _ _)
  have e₂ : k₂ ≤ C := le_max_of_le_left (le_max_right _ _)
  have e₃ : k₃ ≤ C := le_max_of_le_right (le_max_left _ _)
  have e₄ : k₄ ≤ C := le_max_of_le_right (le_max_right _ _)
  have hc := h₁.trans e₁
  exact ⟨min (2*C₀)⁻¹ ((1/2)/C),C,lt_min (by positivity) (by positivity),min_le_left _ _,hc,
    from_bound clifford₁ hc e₁ i₁,from_bound clifford₂ hc e₂ i₂,
    from_bound clifford₁.extra hc e₃ i₃,from_bound clifford₂.extra hc e₄ i₄⟩

end Curvature.Optical.Massive.Graph
