import Curvature.Optical.Massive.Slice.Transfer.Area
import Curvature.Optical.Massive.Besov

/-!
# Uniform transfer for the two massive blocks

For `st:a16-massive:slice` and `st:a16-massive:besov`, a common
chart bound suffices at the original threshold. The zero-order
mapping bound and graph bound are both `Graph.graphCost C`.
The half-order estimate is for both inverse signs and the same
positive-shift gradient on the two Fourier orders.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Slice.Transfer

open Sharp (Cutoff)
open Graph (Models Shifted graphCost graphCost_one)
attribute [local instance] InnerProductSpace.complexToReal

variable {C₀ h η c C K B : ℝ} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] {D : Block W}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

structure Conclusion {P : Small C₀ h η} (M : Models D P C) (hd : D.Clifford) (B : ℝ) : Prop where
  graph : Graph.Conclusion M hd
  estimate : ∀ {d : ℂ} (S : Shifted D P 0 1 d), d = Complex.I ∨ d = -Complex.I →
    ∀ f ∈ D.Hs P.toPlane hd.metric (1/2), AreaEstimate M hd S f B
  orders : Besov.Half M.R₀ B

def OnSlices (C₀ c C B : ℝ) (D : Block W) (hd : D.Clifford) : Prop :=
  ∀ {h η : ℝ} (P : Small C₀ h η), h + η ≤ c →
    ∃ M : Models D P C, Conclusion M hd B

theorem onSlices (hd : D.Clifford) (hK : 1 ≤ K) (H : Supply C₀ c C K D) :
    OnSlices C₀ c C (transferCost C K) D hd := by
  intro h η P hs
  obtain ⟨M,N,hM⟩ := H P hs
  exact ⟨M,M.conclusion hd,fun S => area M hd N hK hM S,two_orders M hK hM⟩

theorem OnSlices.besov {hd : D.Clifford} (H : OnSlices C₀ c C B D hd) :
    Besov.OnSlices C₀ c C B D := by
  intro _ _ P hs
  obtain ⟨M,hM⟩ := H P hs
  exact ⟨M,hM.orders⟩

def SupplyBoth (C₀ : ℝ) : Prop :=
  ∃ c C K : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧ 1 ≤ K ∧
    Supply C₀ c C K block₁ ∧ Supply C₀ c C K block₂

def Slices (C₀ : ℝ) : Prop :=
  ∃ c C B : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧ 1 ≤ graphCost C ∧ 1 ≤ B ∧
    OnSlices C₀ c C B block₁ clifford₁ ∧ OnSlices C₀ c C B block₂ clifford₂

def Families (χ : Cutoff) (C₀ : ℝ) : Prop :=
  ∃ c C L : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧ 1 ≤ L ∧
    Besov.OnFamilies χ C₀ c C L block₁ Besov.entries₁ ∧
    Besov.OnFamilies χ C₀ c C L block₂ Besov.entries₂

theorem uniform_slices (hs : SupplyBoth C₀) : Slices C₀ := by
  obtain ⟨c,C,K,hc,hle,hC,hK,h₁,h₂⟩ := hs
  exact ⟨c,C,transferCost C K,hc,hle,hC,graphCost_one,one_le_transferCost hK,
    onSlices clifford₁ hK h₁,onSlices clifford₂ hK h₂⟩

theorem Slices.besov (hs : Slices C₀) (χ : Cutoff) : Families χ C₀ := by
  obtain ⟨c,C,B,hc,hle,hC,_,hB,h₁,h₂⟩ := hs
  exact Besov.uniform χ ⟨c,C,B,hc,hle,hC,zero_le_one.trans hB,h₁.besov,h₂.besov⟩

theorem uniform_besov (χ : Cutoff) (hs : SupplyBoth C₀) : Families χ C₀ :=
  (uniform_slices hs).besov χ

theorem uniform (χ : Cutoff) (hs : SupplyBoth C₀) : Slices C₀ ∧ Families χ C₀ :=
  ⟨uniform_slices hs,uniform_besov χ hs⟩

end Curvature.Optical.Massive.Slice.Transfer
