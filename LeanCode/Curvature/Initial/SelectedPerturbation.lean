import Curvature.Initial.SelectedPerturbation.Transfer

/-!
# The selected physical perturbation

Lemma `st:fd091-1:perturbation`. The chosen size threshold also
implies the signed seed threshold. The two scalar estimates and
the two conclusions are stated using weak H¹ representatives on
the actual annular domain. The joined physical metric is D.h and
the reference metric is D.g.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
open Inversion (η δ)
open Sobolev (S₃ S₃_pos)
open Annulus (CutoffInput Parameters)
open StripSelection (Frame)
open Extension.Classical (Setup)

variable {c : Extension.Classical.Choices} {A : Setup c} {p₀ : Parameters A}

variable (P : SelectedParameters p₀) (W : SelectedSeed.Selection P) (C' : ℝ)
variable (D : CutoffInput p₀) (hs : D.d.η.toReal ≤ SelectedSeed.threshold P W) (B : Frame)
local notation "εd" => D.d.η.toReal
local notation "V" => SelectedSeed.phase P W D hs B

theorem estimate (hp : 0 < εd) (he : εd ≤ threshold P W C')
    (hM : ∀ σ, AnnularBound (p V σ) PhysicalVelocity.one C') :
    Result D.h D.g V := by
  have H := SelectedSeed.result P W D hs B
  exact transfer P W C' D he H.seed
    (shell P W D (W.family D (hs.trans (min_le_left ..))) B hp (scales P W C' he).2.1) hM

theorem at_threshold (hp : 0 < εd) (he : εd ≤ threshold P W C') :
    let hs := he.trans (threshold_le P W C')
    let v := SelectedSeed.phase P W D hs B
    SelectedSeed.Result P W D hs B ∧
      ((∀ σ, AnnularBound (p v σ) PhysicalVelocity.one C') → Result D.h D.g v) :=
  ⟨SelectedSeed.result ..,estimate P W C' D _ B hp he⟩

theorem uniform (_hc : 1 ≤ C') :
    ∃ εP ∈ Ioc (0:ℝ) 1, ∀ (D : CutoffInput p₀)
      (hs : D.d.η.toReal ≤ SelectedSeed.threshold P W) (B : Frame),
      0 < D.d.η.toReal → D.d.η.toReal ≤ εP →
      (∀ σ, AnnularBound (p (SelectedSeed.phase P W D hs B) σ) PhysicalVelocity.one C') →
      Result D.h D.g (SelectedSeed.phase P W D hs B) :=
  ⟨threshold P W C',threshold_mem P W C',estimate P W C'⟩

theorem perturbation (_hc : 1 ≤ C') :
    ∃ εP ∈ Ioc (0:ℝ) 1, ∃ h : εP ≤ SelectedSeed.threshold P W,
      ∀ (D : CutoffInput p₀) (_ : 0 < D.d.η.toReal) (he : D.d.η.toReal ≤ εP) (B : Frame),
      let v := SelectedSeed.phase P W D (he.trans h) B
      SelectedSeed.Result P W D (he.trans h) B ∧
        ((∀ σ, AnnularBound (p v σ) PhysicalVelocity.one C') → Result D.h D.g v) :=
  ⟨threshold P W C',threshold_mem P W C',threshold_le P W C',
    fun D hp he B => at_threshold P W C' D B hp he⟩

end Curvature.Initial.SelectedPerturbation
