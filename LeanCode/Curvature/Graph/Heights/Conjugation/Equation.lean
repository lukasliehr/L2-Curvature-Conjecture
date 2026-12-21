import Curvature.Graph.Heights.Equation
import Curvature.Graph.Heights.Conjugation.Symmetric

/-!
# Equations specified on symmetric second derivatives

The leading coefficient in `st:fd030-3:heights` need only act
on symmetric matrices. Extend it by the symmetric projection and
use the given a.e. formula on the symmetric weak representative.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Graph.SmoothMap
noncomputable section

namespace Curvature.Graph.Heights
open Conjugation (SymHess)
open scoped Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (Index label working read)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false


def Equation.ofSymmetric
    {U : Set (Rectangle.Domain (D.core.XSpace δ))}
    {F : Rectangle.Domain (D.core.XSpace δ) → d.atlas.Y δ}
    (W : Index S → Set FirstJet)
    (A : Index S → FirstJet → SymHess →L[ℝ] ℝ)
    (B : Index S → FirstJet → ℝ)
    (openSet : ∀ i, IsOpen (W i))
    (leading : ∀ i, ContDiffOn ℝ ∞ (A i) (W i))
    (lower : ∀ i, ContDiffOn ℝ ∞ (B i) (W i))
    (permitted : ∀ i s u, Rectangle.pair s u ∈ U →
      ∀ x ∈ working S i, inputPoint S D hd d i s u x ∈ W i)
    (formula : ∀ i s u, Rectangle.pair s u ∈ U →
      ∀ᵐ x ∂Weighted.vol (working S i), ∃ hQ : ∀ a b,
        inputHessian S D hd d i u x a b = inputHessian S D hd d i u x b a,
        read S i (d.atlas.yRepr δ (F (Rectangle.pair s u))) x =
          A i (inputPoint S D hd d i s u x) ⟨inputHessian S D hd d i u x,hQ⟩ +
            B i (inputPoint S D hd d i s u x)) :
    Equation S D hd d U F where
  W := W
  A i := Conjugation.extend (A i)
  B := B
  openSet := openSet
  leading i := Conjugation.extend_smooth (leading i)
  lower := lower
  permitted := permitted
  formula i s u h := by
    filter_upwards [formula i s u h] with x hx
    obtain ⟨hQ,he⟩ := hx
    rw [Conjugation.extend_apply (A i) _ hQ]
    exact he

end Curvature.Graph.Heights
