import Curvature.Initial.SelectedInverse.Packet
import Curvature.Initial.SelectedExchange.Basic
import Curvature.Initial.SelectedGeometry
import Curvature.Initial.SelectedVelocity
import Curvature.Initial.ScalarPacket.Prepared

/-!
# Uniform parameter choices for the physical inverse
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedInverse
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Data Sign p)
open Optical.NormalData (plus minus)
open CauchyRows (Rows X X₂)
open FIO.Coercivity (Hypotheses AnnularBound velocity spatial)
open FIO.Spectral (Energy)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {τ : ℝ} {D : Data g h u (3/2)}
    {d : FIO.Branch.Data}

open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open StripSelection (Frame)
open SelectedGeometry (parameters input)
variable {c₀ : Choices} {A : Setup c₀} {p₀ : Parameters A}
    (P : SelectedParameters p₀) (W : SelectedSeed.Selection P)
    (L : SelectedGraphs.Constants W.strip P.spatial)

def Invertible (g h : Field) (u : Seed) :=
  ∃ (d : Data g h (p u minus) (3/2)) (r : Rows d 4), Realization d r

theorem invertible (hc : Hypotheses D d τ) (hη : Inversion.η g ≤ 1/2)
    (hδ : 9 * ENNReal.ofReal Sobolev.S₃ * Inversion.δ g h ≤ 1/4) : Invertible g h u :=
  ⟨SelectedExchange.seed D,_,realize (SelectedExchange.transfer hc) hη hδ⟩

def threshold (K δ : ℝ) :=
  min (SelectedPerturbation.threshold P W K)
    (min (FIO.SelectedChart.threshold (parameters W L) (cutoff P.frequency))
      (min δ (128*K)⁻¹))

variable {K δ ε : ℝ}

theorem threshold_le :
    threshold P W L K δ ≤ SelectedSeed.threshold P W :=
  (min_le_left ..).trans (SelectedPerturbation.threshold_le ..)

theorem threshold_mem (hK : 1 ≤ K) (hδ : 0 < δ) :
    threshold P W L K δ ∈ Ioc (0:ℝ) p₀.η₁ :=
  ⟨lt_min (SelectedPerturbation.threshold_mem P W K).1
      (lt_min (FIO.SelectedChart.threshold_mem ..).1 (lt_min hδ (by positivity))),
    (threshold_le P W L).trans (SelectedSeed.range P W).2⟩

theorem small (hK : 1 ≤ K) (hs : ε ≤ threshold P W L K δ) :
    ε ≤ SelectedPerturbation.threshold P W K ∧
    ε ≤ FIO.SelectedChart.threshold (parameters W L) (cutoff P.frequency) ∧
    ε ≤ δ ∧ K*ε ≤ 1/128 := by
  simp only [threshold,le_min_iff] at hs
  obtain ⟨ha,hb,hc,hd⟩ := hs
  rw [← one_div,le_div_iff₀ (by positivity)] at hd
  exact ⟨ha,hb,hc,by linarith only [hd]⟩

theorem positive (hK : 1 ≤ K) (T : CutoffInput p₀) (B : Frame)
    (hp : 0 < T.d.η.toReal) (hs : T.d.η.toReal ≤ threshold P W L K δ)
    (hh : T.d.η.toReal ≤ (parameters W L).ε₀)
    (H : PacketReflection.Result (input W L T ⟨hp,hh⟩ B) K)
    (hm : ∀ σ, AnnularBound (p (input W L T ⟨hp,hh⟩ B).u σ) PhysicalVelocity.one K)
    (hq : ∀ σ j, AnnularBound (p (input W L T ⟨hp,hh⟩ B).u σ)
      (spatial (input W L T ⟨hp,hh⟩ B).u σ j) (K*T.d.η.toReal))
    (hv : ∀ σ, AnnularBound (p (input W L T ⟨hp,hh⟩ B).u σ)
      (velocity T.g (input W L T ⟨hp,hh⟩ B).u σ) (K*T.d.η.toReal)) :
    Invertible T.h T.g (SelectedSeed.phase P W T (hs.trans (threshold_le P W L)) B) := by
  obtain ⟨h₀,h₁,_,hτ⟩ := small P W L hK hs
  have Hseed := (SelectedGeometry.physical W L T ⟨hp,hh⟩ B).data
  have hs₀ := hs.trans (threshold_le P W L)
  have hc := SelectedPerturbation.estimate P W K T hs₀ B hp h₀ hm
  have hf := SelectedVelocity.total Hseed hc hv
  have hh' := paired (input W L T ⟨hp,hh⟩ B) (cutoff P.frequency) h₁ H Hseed hK hτ hq hf
  exact invertible hh' hc.eta hc.small

end Curvature.Initial.SelectedInverse
