import Curvature.Initial.SelectedInverse.Selection
import Curvature.Initial.SelectedExchange
import Curvature.Initial.SelectedFlat
import Curvature.Initial.ScalarPacket
import Curvature.Initial.ScalarPacket.Annular

/-!
# Both signs and both sizes at one uniform threshold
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

theorem flat (χ : FrequencyCutoff) (H : Data g h u (3/2)) (hg : g = fun _ => 1)
    (hh : h = fun _ => 1) (hu : u = Inversion.flat) : Invertible g h u := by
  subst g h u
  obtain ⟨d,hD⟩ := SelectedFlat.flat (cutoff χ) H
  exact invertible hD SelectedFlat.metric_bounds.1 SelectedFlat.metric_bounds.2

theorem at_size {K δ : ℝ} (hK : 1 ≤ K) (hδ : δ ≤ (parameters W L).ε₀)
    (hw : ∀ {ε : ℝ} (J : PacketInput.Input (parameters W L) ε),
      ε ≤ δ → PacketReflection.Result J K)
    (T : CutoffInput p₀) (hs : T.d.η.toReal ≤ threshold P W L K δ) (B : Frame) :
    let ht := hs.trans (threshold_le P W L)
    SelectedSeed.Result P W T ht B ∧ Invertible T.h T.g (SelectedSeed.phase P W T ht B) := by
  have ht := hs.trans (threshold_le P W L)
  have he := SelectedSeed.result P W T ht B
  refine ⟨he,?_⟩
  rcases (show 0 ≤ T.d.η.toReal from ENNReal.toReal_nonneg).eq_or_lt with hz|hp
  · obtain ⟨hg,ha,_,hu,_⟩ := he.zero hz.symm
    exact flat P.frequency he.seed.data hg ha hu
  obtain ⟨_,_,hd,_⟩ := small P W L hK hs
  have hx := hd.trans hδ
  have hr := hw (input W L T ⟨hp,hx⟩ B) hd
  exact positive P W L hK T B hp hs hx hr (ScalarPacket.mass hr)
    (ScalarPacket.spatial hr) (ScalarPacket.velocity hr)

include L in
theorem uniform :
    ∃ ε ∈ Ioc (0:ℝ) p₀.η₁, ∃ h : ε ≤ SelectedSeed.threshold P W,
      ∀ (T : CutoffInput p₀) (hs : T.d.η.toReal ≤ ε) (B : Frame),
        SelectedSeed.Result P W T (hs.trans h) B ∧
        Invertible T.h T.g (SelectedSeed.phase P W T (hs.trans h) B) := by
  obtain ⟨K,hK,δ,hδ,hw⟩ := ScalarPacket.conclusion (parameters W L) P.partitions
  exact ⟨threshold P W L K δ,threshold_mem P W L hK hδ.1,
    threshold_le P W L,at_size P W L hK hδ.2 hw⟩

end Curvature.Initial.SelectedInverse
