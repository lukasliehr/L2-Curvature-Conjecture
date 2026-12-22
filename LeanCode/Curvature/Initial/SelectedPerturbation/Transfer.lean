import Curvature.Initial.SelectedPerturbation.Scale

/-!
# Physical velocity correction on the selected joined data

Both scalar input comparisons use the same signed phases as the
correction. No bound on a nonconstant amplitude is required as an
input. The shell estimates are applied at the original degree and
on the same normalized spatial coordinates.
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
variable (D : CutoffInput p₀)
local notation "εd" => D.d.η.toReal

theorem exterior (H : PhysicalSeed.Result D.h D.g u (W.C * εd))
    (h : Shell u ((buffer P W).C' P.spatial)) (σ : Sign) :
    PhysicalVelocity.Outer (coefficient P W C') u σ := by
  refine ⟨?_,fun _ hx w => (six H.data h hx σ w).trans (outer_le P W C')⟩
  intro x _ w
  rw [q,Optical.NormalData.column_norm]
  exact (H.signed σ).gradient w x

theorem transfer (hs : εd ≤ threshold P W C')
    (H : PhysicalSeed.Result D.h D.g u (W.C * εd))
    (h : Shell u ((buffer P W).C' P.spatial))
    (hM : ∀ σ, AnnularBound (p u σ) PhysicalVelocity.one C') :
    Result D.h D.g u := by
  obtain ⟨hf,hd,hη,hh,hc⟩ := budget (transfer_one P W C') (metric_one P W)
    (scales P W C' hs).2.2.2 (normalized P W D)
  refine ⟨hf,hd,hη,hh,fun σ => ?_⟩
  have he : EqOn D.h D.g (ball (0:Space) (3/4)) :=
    fun x hx => (D.inner (mem_ball_zero_iff.mp hx).le).1.symm
  have hT := (PhysicalVelocity.estimate _ (coefficient_one P W C')).choose_spec.2
    H.data (W.strip.normalized D).elliptic.2 he (exterior P W C' D H h σ)
    (enlarge (hM σ) (scalar_le P W C')) hd
  exact enlarge hT hc

variable (S : NormalPacket.Member W.strip D) (B : Frame)
local notation "V" => CutoffData.U P.spatial (StripSelection.phase S B)

theorem shell (hp : 0 < εd) (hs : εd ≤ (buffer P W).δ) :
    Shell V ((buffer P W).C' P.spatial) := by
  have h := (buffer P W).estimates P.spatial D hp hs S B
  exact ⟨(buffer P W).nonnegative' P.spatial,fun x hx w i j hj =>
    (h.cut x hx w i j hj).trans (mul_le_of_le_one_right
      ((buffer P W).nonnegative' _ _) (hs.trans (buffer P W).unit))⟩

theorem seed (hp : 0 < εd) (hs : εd ≤ W.εS) :
    PhysicalSeed.Result D.h D.g V (W.C * εd) := by
  obtain ⟨hl,hh⟩ := PhysicalSeed.small W.one hp.le hs
  have ha := W.estimates D hp hl S B
  have hd := W.strip.normalized D
  exact PhysicalSeed.result (AuxiliaryMetric.physical D) (AuxiliaryMetric.auxiliary D)
    hd.elliptic.1 (fun _ hx => (hd.core _ hx).1) (fun _ hx => (hd.outer _ hx).1)
    (ha.smooth P.spatial) (fun _ hx _ => CutoffData.U_exterior P.spatial _ hx)
    hh (ha.full P.spatial)

theorem selected (hp : 0 < εd) (hs : εd ≤ threshold P W C')
    (hM : ∀ σ, AnnularBound (p V σ) PhysicalVelocity.one C') :
    Result D.h D.g V := by
  have hb := scales P W C' hs
  exact transfer P W C' D hs (seed P W D S B hp (hb.1.trans (min_le_left ..)))
    (shell P W D S B hp hb.2.1) hM

end Curvature.Initial.SelectedPerturbation
