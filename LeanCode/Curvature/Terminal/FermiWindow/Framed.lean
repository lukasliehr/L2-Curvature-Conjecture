import Curvature.Coulomb.Restart.WindowFamily
import Curvature.Terminal.FermiWindow.CoulombTrace

/-!
# The framed interval of a normal Coulomb window with a Fermi frame

Part of the proof of `st:fd198-2:fermi-window`. Let the frame F of a normal Coulomb window satisfy
the Fermi equation and let its external rotational norm be at most `γ₀`. Then the logarithm
`φ(t) = Φ(g(t),F(t))` and the rotated frame `e = F exp φ` form a framed interval: φ is smooth with
values in the skew matrices, `D_xφ` is a path in every `H^q(dx)`, φ is a path in `X_e`, and e
satisfies the Coulomb condition (S4).
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.FermiWindow

open Connection.Fermi (EllipticPath RotatedFrame gradient_of_partials)
open Coulomb (FamilySmooth Mat₃ Skew₃ WindowData familySmooth_iff frameArray windowThreshold)
open Coulomb.Leaf (Fermi lift)
open Coulomb.Window (SobolevPath)
open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Sobolev (axis classicalGradient)

variable {a b C_S K C_A γ : ℝ} (D : WindowData a b C_S K C_A)

/-- The logarithm of the window as a function of time and space with values in the matrices. -/
def angle (z : Event) : Mat₃ := (D.leafLogarithm z.1).representative z.2

/-- The columns of the rotated frame of the window as functions of time and space. -/
def rotated (j : Fin 3) (z : Event) : X := D.normalizedFrame z.1 j z.2

/-- The rotated frame is `e_j = F_i (exp φ)^i_j`. -/
theorem rotated_apply (j : Fin 3) (z : Event) :
    rotated D j z = ∑ i, NormedSpace.exp (angle D z) i j • D.E i z := rfl

variable {D} (hab : a < b) (hγ : γ ≤ windowThreshold C_S K)
    (h : ∀ t (ht : t ∈ Icc a b), D.connectionNorm ht ≤ γ)

include hγ h

theorem angle_family : FamilySmooth a b (angle D) := by
  obtain ⟨-,-,h₁,-⟩ := D.smooth_family hγ h
  rw [Coulomb.familySmooth_iff_contDiffOn D.le] at h₁ ⊢
  exact Skew₃.subtypeL.contDiff.comp_contDiffOn h₁

/-- `D_xφ` is a smooth path in every `H^q(dx)`. -/
theorem angle_gradient (q : ℕ) :
    SobolevPath a b ⊤ q fun t => classicalGradient fun x : X => angle D (t,x) := by
  obtain ⟨-,h₁,-⟩ := D.smooth_family hγ h
  refine gradient_of_partials fun i => (((h₁ q).component i).linear Skew₃.subtypeL).congr
    fun t ht => funext fun x => ?_
  have hs := (D.leafLogarithm_regular ht
    ((h t ht).trans (hγ.trans Coulomb.windowThreshold_le))).1
  have hd := (Skew₃.subtypeL.hasFDerivAt (x := (D.leafLogarithm t).representative x)).comp x
    (hs.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun L : X →L[ℝ] Mat₃ => L (axis i)) hd.fderiv

/-- φ is a smooth path in the space `X_e`. -/
theorem angle_elliptic : EllipticPath a b ⊤ fun t (x : X) => angle D (t,x) :=
  EllipticPath.linear D.le ⟨D.leafLogarithm,(D.smooth_family hγ h).1,fun t _ =>
    (D.leafLogarithm t).representative_ae.symm⟩ Skew₃.subtypeL

include hab

/-- The Fermi frame, the logarithm and the rotated frame satisfy the interval conditions. -/
theorem rotated_frame (hF : ∀ i, Fermi (D.slab hab) (lift (D.E i)))
    (hp : ∀ q, SobolevPath a b ⊤ q fun t => classicalGradient fun x : X =>
      frameArray fun i => D.E i (t,x)) :
    RotatedFrame (D.slab hab) a b D.E (angle D) (rotated D) where
  smooth_frame i := (familySmooth_iff hab).mp (D.smooth_E i)
  fermi := hF
  initial := D.ortho a (left_mem_Icc.mpr D.le)
  smooth_angle := (familySmooth_iff hab).mp (angle_family hγ h)
  skew p _ := ((D.leafLogarithm p.1).representative p.2).property
  frame_path := hp
  angle_path := angle_gradient hγ h
  angle_elliptic := angle_elliptic hγ h
  rotation p _ j := rotated_apply D j p

/-- The rotated frame satisfies the Coulomb condition (S4). -/
theorem rotated_coulomb {z : Event} (hz : z ∈ (D.slab hab).slab) (j l : Fin 3) :
    coulombSum (D.slab hab) (rotated D) j l z = 0 := by
  have hη := (h z.1 hz.1).trans (hγ.trans Coulomb.windowThreshold_le)
  have hs (j : Fin 3) : Slab.Smooth (Icc a b) (rotated D j) :=
    (familySmooth_iff hab).mp ((D.smooth_family hγ h).2.2.2.1 j)
  refine (coulombSum_trace (D.slab hab) hs ⟨z.1,hz.1⟩ z.2 (D.normalizedFrame_frame hz.1 hη)
    j l).trans ?_
  rw [Coulomb.Leaf.rotation_eq]
  exact congrArg (fun B : Mat₃ => B j l) (D.normalizedConnection_trace hz.1 hη z.2)

/-- The framed interval of a normal Coulomb window with a Fermi frame. -/
def framed (hF : ∀ i, Fermi (D.slab hab) (lift (D.E i)))
    (hp : ∀ q, SobolevPath a b ⊤ q fun t => classicalGradient fun x : X =>
      frameArray fun i => D.E i (t,x)) : FramedWindow (D.slab hab) (rotated D) a b where
  F := D.E
  φ := angle D
  rotated := rotated_frame hab hγ h hF hp
  coulomb _ hz := rotated_coulomb hab hγ h hz

end Curvature.Terminal.FermiWindow
