import Curvature.Optical.NormalRays.Bounds
import Curvature.Exterior.ScaledPhase.Germs

/-!
# Smooth signed Hamiltonian off the zero section

Lemma `st:fd031-1:symbol-derivatives`. The open representative of the
quadratic form is positive on a neighbourhood of each nonzero momentum.
Its spatial and momentum gradients have smooth germs on the same side
of each cap.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Space)
open Slab (Germ side)
open Exterior.ScaledPhase (germ_gradient germ_spatial reindex germ_pair)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

abbrev State := Space × Space

def operator : Mat →L[ℝ] Space →L[ℝ] Space :=
  ((LinearMap.toContinuousLinearMap.trans
    (LinearEquiv.refl ℝ (Space →L[ℝ] Space))).comp
      Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap

theorem operator_apply (A : Mat) (v : Space) : operator A v = op A v := rfl

theorem sign_abs (σ : Sign) : |-σ.val| = 1 := by
  rcases σ.property with h|h <;> simp [h]

variable {B : NormalBounds} (D : NormalData B) (σ : Sign) {t : ℝ} (ht : t ∈ Icc 0 B.L)
    (x : Space) {p : Space} (hp : p ≠ 0)

local notation "I" => Icc 0 B.L

def field (z : ℝ × State) := (-D.Hp σ z.1 z.2.1 z.2.2,D.Hx σ z.1 z.2.1 z.2.2)

include ht hp

theorem Q_pos : 0 < bilinear (D.Q (t,x)) p p :=
  (mul_pos B.lower_positive (sq_pos_of_pos (norm_pos_iff.mpr hp))).trans_le
    (D.Q_bounds ht x p).1

theorem rho_germ :
    Germ I (fun z : ℝ × State => D.rho z.1 z.2.1 z.2.2) (t,x,p) := by
  let a := fun z : ℝ × State => (z.1,z.2.1)
  have ha : ContDiff ℝ ∞ a := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hm : MapsTo a (side I State) (side I Space) := fun _ h => ⟨h.1,mem_univ _⟩
  have hz : (t,x,p) ∈ side I State := ⟨ht,mem_univ _⟩
  have hQ := reindex (x := (t,x,p)) ha hm (D.smooth_Q _ (hm hz))
  have hv : Germ I (fun z : ℝ × State => z.2.2) (t,x,p) :=
    ⟨univ,_,isOpen_univ,mem_univ _,(contDiff_snd.comp contDiff_snd).contDiffOn,.rfl⟩
  have h : ContDiff ℝ ∞ (fun z : Mat × Space => bilinear z.1 z.2 z.2) :=
    contDiff_snd.inner ℝ ((operator.contDiff.comp contDiff_fst).clm_apply contDiff_snd)
  have hu := (germ_pair hQ hv).postcomp hz isOpen_univ (mem_univ _) h.contDiffOn
  exact hu.postcomp (a := Real.sqrt) hz isOpen_Ioi (D.Q_pos ht x hp)
    (contDiffOn_id.sqrt fun _ hr => (show (0:ℝ) < _ from hr).ne')

theorem H_germ : Germ I (fun z : ℝ × State => D.H σ z.1 z.2.1 z.2.2) (t,x,p) :=
  (D.rho_germ ht x hp).postcomp (a := fun r => -σ.val * r) ⟨ht,mem_univ _⟩
    isOpen_univ (mem_univ _) (contDiff_const.mul contDiff_id).contDiffOn

theorem Hx_germ : Germ I (fun z : ℝ × State => D.Hx σ z.1 z.2.1 z.2.2) (t,x,p) :=
  germ_gradient (D.H_germ σ ht x hp)

theorem Hp_germ : Germ I (fun z : ℝ × State => D.Hp σ z.1 z.2.1 z.2.2) (t,x,p) := by
  let a := fun z : ℝ × State => (z.1,z.2.2,z.2.1)
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hm : MapsTo a (side I State) (side I State) := fun _ h => ⟨h.1,mem_univ _⟩
  have h := reindex (x := (t,p,x)) ha hm (D.H_germ σ ht x hp)
  exact reindex (x := (t,x,p)) ha hm (germ_gradient h)

theorem field_germ : Germ I (D.field σ) (t,x,p) :=
  germ_pair ((D.Hp_germ σ ht x hp).postcomp (a := Neg.neg) ⟨ht,mem_univ _⟩
    isOpen_univ (mem_univ _) contDiff_id.neg.contDiffOn) (D.Hx_germ σ ht x hp)

theorem H_smooth : ContDiffAt ℝ ∞ (fun z : State => D.H σ t z.1 z.2) (x,p) :=
  germ_spatial ht (D.H_germ σ ht x hp)

theorem Hx_smooth : ContDiffAt ℝ ∞ (fun z : State => D.Hx σ t z.1 z.2) (x,p) :=
  germ_spatial ht (D.Hx_germ σ ht x hp)

theorem Hp_smooth : ContDiffAt ℝ ∞ (fun z : State => D.Hp σ t z.1 z.2) (x,p) :=
  germ_spatial ht (D.Hp_germ σ ht x hp)

end Curvature.Optical.NormalData
