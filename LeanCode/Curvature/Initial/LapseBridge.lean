import Curvature.Initial.LapseBridge.Equation

/-!
# From the graph equation to the resolvent estimate

Lemma `st:fd069-2:differentiated`, step 1 and the application of
`st:fd069-2:branch-energy` in step 5. Smoothness and decay of the
scalar source follow from the divergence equation on the closed
prefix. No ambient derivative estimate for the differentiated
constraint term is needed for path regularity.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Real InnerProductSpace Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LapseBridge
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed slope strip labels)
open RicciCoordinates (Mat form)
open Continuity (times box Incoming)
open Local (rotate)
open BranchEnergy (Scalar spatial)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

open MeasurableScale (Data)

theorem data_G : Data b (Function.uncurry (G H)) := by
  let L := StripParabolic.space
  let Y := fun i => L i (L i (Function.uncurry (p H)))
  let Z := fun i => L i (Function.uncurry (BranchEnergy.flux (K H) (p H) i) + Function.uncurry (F H i))
  have hy : Data b (fun w => ∑ i, Y i w) :=
    StripParabolic.two (a := Y) fun i =>
      StripParabolic.space_data (StripParabolic.space_data (data_p H) i) i
  have hz : Data b (fun w => ∑ i, Z i w) :=
    StripParabolic.two (a := Z) fun i =>
      StripParabolic.space_data (StripParabolic.add (data_flux H i) (data_F H i)) i
  refine StripParabolic.equivalent (StripParabolic.sub (StripParabolic.sub (data_q H) hy) hz) ?_
  rintro ⟨s,y⟩ hw
  exact (sub_eq_iff_eq_add.mpr ((classical H s hw.1 y).trans (add_comm _ _))).symm

theorem regular_G : BranchEnergy.Regular b (G H) := BranchEnergy.Regular.of_decay (data_G H)

theorem source_finite :
    BranchEnergy.source b (F H) (dF H) (G H) < ⊤ := by
  obtain ⟨v,hv⟩ := regular_G H
  choose w hw using regular_F H
  rw [BranchEnergy.source_eq (dF := dF H) (data_p H).lower hw (fun i => time_jet H (smooth_F H i)) hv]
  exact ENNReal.ofReal_lt_top

theorem estimate (hs : BranchEnergy.coefficientSize b (K H) (dK H) ≤
    ENNReal.ofReal BranchEnergy.threshold) :
    BranchEnergy.energy b (p H) (q H) ≤
      ENNReal.ofReal BranchEnergy.constant * BranchEnergy.source b (F H) (dF H) (G H) :=
  (BranchEnergy.estimate H.interval.1 H.interval.2 (regular_p H) (time_jet H (smooth_p H))
    (smooth_slices H (smooth_q H)) (regular_G H) (regular_F H)
    (fun i => time_jet H (smooth_F H i)) (regular_flux H)
    (fun i j => smooth_slices H (smooth_K H i j))
    (fun i j => smooth_slices H (smooth_dK H i j))
    (fun i j => time_jet H (smooth_K H i j))
    (p_zero H) (F_zero H) (classical H) hs).1

theorem estimate_entries {σ : ℝ} (hn : 0 ≤ σ) (hs : σ ≤ BranchEnergy.threshold)
    (hb : ∀ i j t, t ∈ times b → eLpNorm (K H i j t) ⊤ volume ≤ ENNReal.ofReal σ)
    (hj : ∀ i j l t, t ∈ times b →
      ForcedStrip.Norms.size (1/2) (BranchEnergy.embed (spatial l (K H i j t))) ≤ ENNReal.ofReal σ)
    (hv : ∀ i j t, t ∈ times b → eLpNorm (dK H i j t) 4 volume ≤ ENNReal.ofReal σ) :
    BranchEnergy.energy b (p H) (q H) ≤
      ENNReal.ofReal BranchEnergy.constant * BranchEnergy.source b (F H) (dF H) (G H) :=
  BranchEnergy.estimate_entries H.interval.1 H.interval.2 (regular_p H) (time_jet H (smooth_p H))
    (smooth_slices H (smooth_q H)) (regular_G H) (regular_F H)
    (fun i => time_jet H (smooth_F H i)) (regular_flux H)
    (fun i j => smooth_slices H (smooth_K H i j))
    (fun i j => smooth_slices H (smooth_dK H i j))
    (fun i j => time_jet H (smooth_K H i j))
    (p_zero H) (F_zero H) (classical H) hn hs hb hj hv

end Curvature.Initial.LapseBridge
