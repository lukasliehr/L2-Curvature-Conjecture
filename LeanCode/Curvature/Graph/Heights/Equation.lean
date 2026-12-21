import Curvature.Graph.SmoothMap.Labels
import Curvature.Graph.SmoothMap.Rows
import Curvature.Graph.Heights.Basic

/-!
# A second order equation in the working charts

Hypotheses for Lemma 28.24. Keep the coefficients and coordinate
domains arbitrary. The Hessian in the formula is the symmetric weak
representative for the input height. An extension of a symmetric
coefficient to the full space is therefore read only on symmetric
arguments almost everywhere.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Graph.SmoothMap
noncomputable section

namespace Curvature.Graph.Heights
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

abbrev FirstJet := X × ℝ × Slope

def inputPoint (i : Index S) (s : ℝ) (u : D.core.XSpace δ) (x : X) : FirstJet :=
  let v := read S i (rep D hd d u)
  (x,s + v x,fderiv ℝ v x)

def inputHessian (i : Index S) (u : D.core.XSpace δ) :=
  Graph.second (working S i) (read S i (rep D hd d u))

structure Equation (U : Set (Rectangle.Domain (D.core.XSpace δ)))
    (F : Rectangle.Domain (D.core.XSpace δ) → d.atlas.Y δ) where
  W : Index S → Set FirstJet
  A : Index S → FirstJet → Hess →L[ℝ] ℝ
  B : Index S → FirstJet → ℝ
  openSet : ∀ i, IsOpen (W i)
  leading : ∀ i, ContDiffOn ℝ ∞ (A i) (W i)
  lower : ∀ i, ContDiffOn ℝ ∞ (B i) (W i)
  permitted : ∀ i s u, Rectangle.pair s u ∈ U →
    ∀ x ∈ working S i, inputPoint S D hd d i s u x ∈ W i
  formula : ∀ i s u, Rectangle.pair s u ∈ U →
    read S i (d.atlas.yRepr δ (F (Rectangle.pair s u))) =ᵐ[Weighted.vol (working S i)]
      fun x => A i (inputPoint S D hd d i s u x) (inputHessian S D hd d i u x) +
        B i (inputPoint S D hd d i s u x)

end Curvature.Graph.Heights
