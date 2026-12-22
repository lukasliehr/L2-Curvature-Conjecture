import Curvature.Initial.FarPacket.Tangent
import Curvature.Initial.RowIntegral

/-!
# Single caps, separated pairs and low frequencies

Lemma `st:fd085-1:far`. A single pair of thresholds and a single
cost apply before the frequency, input, and separation integer
are supplied. Equal coarse labels cannot be antipodal, so the
same estimate gives both separated tests.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FarPacket
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open PacketInput (Parameters Input Word)
open Inversion (Seed Amplitude)
open WordDerivatives (amplitude)
open SmoothProfile (Sizes)
open ScalarAssembly (Partitions P1 P2 P3 P5 Tangent band width AngleSupport BallSupport cap K₁)
open Optical.NormalData (plus)
open Differentiate (normalization)
open DiagonalCaps (Side Caps)
open Bounds (Bounded)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

theorem far_of_rows (hrows : ∀ a, NearSupply.RowsBound a)
    (P : Parameters) (W : Word) (N : Partitions) {B : ℝ} (hB : 2 ≤ B) :
    Statement P W N B := by
  obtain ⟨Cn,hcn,hnear⟩ := NearSupply.assembly (hrows (params P W N B))
  let C := max 1 (max (singleCost P W N B) (pairCost P W Cn))
  have hc : 1 ≤ C := le_max_left ..
  have h₀ : singleCost P W N B ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hc' : pairCost P W Cn ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨level N,level_one N,_,threshold (P := P) (N := N),C,hc,?_⟩
  intro L hL hv ε D he hb
  have ht := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 64) P.pos)).mp
    (le_min_iff.mp he).2
  have hs : P.C * ε ≤ N.margin / 64 := by linarith only [ht]
  have h₁ := p1 D W N hB hc h₀ hb
  have h₂ {Λ : ℝ} := tangent D W (Λ := Λ) N hb hB hL hs hcn hnear hc' h₁
  have hn := mul_nonneg h₁.nonneg D.small.1.le
  refine ⟨h₁,⟨hB,hv,hn,?_⟩,⟨hB,hv,hn,?_⟩,p5 D W N hB hc h₀ hb⟩
  · intro Λ hΛ f hf i j hij hd
    apply h₂ hΛ hf i j _ hd
    rw [hij]
    intro ho
    have hh := N.opposite_center ho
    rw [dist_self] at hh
    exact (Real.sqrt_nonneg _).not_gt hh
  intro Λ hΛ f hf i j _ hfar
  exact h₂ hΛ hf i j hfar.2 hfar.1

theorem far (P : Parameters) (W : Word) (N : Partitions) {B : ℝ} (hB : 2 ≤ B) :
    Statement P W N B :=
  far_of_rows RowIntegral.rows P W N hB

end Curvature.Initial.FarPacket
