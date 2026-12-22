import Curvature.Initial.GluedLeaves.Graphs
import Curvature.Initial.GluedLeaves.Estimate

/-!
# Glued graphs in the normalized chart

Lemma `st:initial-cont:cartesian-buffer:leaves`. All levels use the
same cutoff phase and the normalized auxiliary metric of this input.
The bounds are uniform over all cutoffs having the same derivative
supremum, with a single Borel choice of positive rotations.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GluedLeaves
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope vertical horizontal)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open SelectedCutoff (cost cost_nonneg)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open GlobalHeight (height Y inverse)
open RicciCoordinates (form)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {L C ε : ℝ} {w : Sphere} {x : Ambient} {g : Field} {u : Seed}

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable (P : Preparation p) (d : CutoffInput p)
    (S : Strip.Uniform d.d.η.toReal P.D₀ P.CL P.CG d.g d.k)
    (B : Frame) (a : CutoffData.Spatial)
local notation "F" => phase S B
local notation "εd" => d.d.η.toReal

theorem estimate (hp : 0 < εd) (hs : εd ≤ threshold P (cost a)) :
    Result d.g (U a F) (constant P (cost a)) εd := by
  obtain ⟨ho,ht,hsmall⟩ := smallness P hs
  have ha := P.prepared d ht hp
  have hm := SelectedCutoff.smooth S B a
  have hk := K_one P (cost_nonneg a)
  have hc := one P (cost a)
  have hl : K P (cost a) ≤ constant P (cost a) := (le_max_left ..).trans (le_max_right ..)
  have hb : 8/3 * K P (cost a) ≤ constant P (cost a) := (le_max_right ..).trans (le_max_right ..)
  refine ⟨four ..,hsmall,⟨ha.metric,ha.positive⟩,ha.bounds,hm,
    fun w x => (close P d S B a ho w x).trans (mul_le_mul_of_nonneg_right hl hp.le),
    fun _ _ hx => CutoffData.U_exterior a F hx,?_⟩
  intro w Q hQ hw
  have he : GlobalHeight.direction Q = w.val := hw
  refine ⟨hQ,(hm.comp (contMDiff_id.prodMk contMDiff_const)).contDiff,
    by positivity,by linarith only [hsmall],?_,?_⟩
  · intro x
    rw [he]
    exact (close P d S B a ho w x).trans
      (by linarith only [mul_le_mul_of_nonneg_right hb hp.le])
  · intro x hx
    rw [he]
    exact CutoffData.U_exterior a F hx

theorem uniform (P : Preparation p) (L : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ε₀ ∈ Ioc (0:ℝ) 1, ε₀ ≤ P.threshold ∧
      ∀ a : CutoffData.Spatial, cost a = L →
        ∀ d : CutoffInput p, 0 < d.d.η.toReal → d.d.η.toReal ≤ ε₀ →
          ∀ (S : Strip.Uniform d.d.η.toReal P.D₀ P.CL P.CG d.g d.k) (B : Frame),
          Result d.g (U a (phase S B)) C d.d.η.toReal := by
  refine ⟨constant P L,one ..,threshold P L,threshold_mem ..,(smallness P le_rfl).2.1,?_⟩
  rintro a rfl d hp hs S B
  exact estimate P d S B a hp hs

theorem leaves (q : CutoffData.Choices p) (L : ℝ) :
    ∃ P : Preparation p, P.dyadic = q.dyadic ∧ P.Cp = max q.C₀ (√2 * P.Cdata) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∃ ε₀ ∈ Ioc (0:ℝ) 1, ∃ h : ε₀ ≤ P.threshold,
      ∀ a : CutoffData.Spatial, cost a = L →
        ∀ (d : CutoffData.Datum p) (hs : d.val.d.η.toReal ≤ ε₀) (B : Frame),
          Result d.val.g (U a (phase (P.uniform d.val (hs.trans h)) B)) C d.val.d.η.toReal := by
  obtain ⟨P,hd,hc⟩ := SelectedStrip.of_cutoff q
  obtain ⟨C,hC,ε₀,hε,ht,H⟩ := uniform P L
  exact ⟨P,hd,hc,C,hC,ε₀,hε,ht,fun a ha d hs B =>
    H a ha d.val d.property hs (P.uniform d.val (hs.trans ht)) B⟩

end Curvature.Initial.GluedLeaves
