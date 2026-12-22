import Curvature.Initial.Cap.Data

/-!
# Physical and auxiliary fields on the closed overlap

Lemma 72.17, `st:a16-optical-cap:metric`. At any normalized scale
R use the original witness at 4R. For the cutoff fields use the
same witness on the two open plateaus and count both boundary
spheres in the closed transition shell.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Cap
open Extension.Classical (Choices Setup X Sym eSym Matrix3 classicalPartial matrixField
  shellA entries entries_e)
open Extension.Classical.Interior.Holder (asMatrix)
open Annulus (CutoffInput Parameters cNorm shell)
open Annulus.Auxiliary (matrix_norm L L_ge annular)
open Parabolic.Graph (Field)
open Parabolic.Graph.Coefficient (directional_post)
open Sobolev (directional coordinateDirections)

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

def overlap := {x : X | 5/8 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

def shellNorm (h l : Field) (m : ℕ) :=
  cNorm overlap m (fun x => h x - 1) + cNorm overlap m l

theorem matrix_partial {f : X → Sym} (hf : ContDiff ℝ ∞ f) (a : Weighted.Index) (x : X) :
    ‖classicalPartial a (matrixField f) x‖ = ‖classicalPartial a f x‖ := by
  change ‖directional (coordinateDirections a) (asMatrix ∘ f) x‖ = _
  exact (congrArg (fun z : Matrix3 => ‖z‖)
    (congrFun (directional_post asMatrix hf (coordinateDirections a)) x)).trans (matrix_norm _)

theorem matrix_cNorm {f : X → Sym} (hf : ContDiff ℝ ∞ f) (K : Set X) (m : ℕ) :
    cNorm K m (matrixField f) = cNorm K m f := by
  simp only [cNorm,← ofReal_norm,matrix_partial hf]

theorem subtract (v : Sym) : asMatrix (v - eSym) = asMatrix v - 1 := by
  rw [map_sub]
  exact congrArg (asMatrix v - ·) entries_e

theorem physical_deviation : (fun x => D.h x - 1) =
    matrixField (fun x => Atoms.NormalizedWeights.scaleH D.w.g x - eSym) :=
  funext fun x => (subtract (D.w.g ((4:ℝ) • x))).symm

theorem scaled (m : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    cNorm shellA m (fun x => D.h (R • x) - 1) +
      cNorm shellA m (fun x => R • D.l (R • x)) ≤
      ENNReal.ofReal (p.W.Cm m * D.d.η.toReal / (4*R)) := by
  let v := fun x : X => D.w.g ((4*R) • x) - eSym
  let z := fun x : X => (4*R) • D.w.k ((4*R) • x)
  have hc : ContDiff ℝ ∞ (fun x : X => (4*R) • x) := contDiff_id.const_smul _
  have hv : ContDiff ℝ ∞ v := (D.bounds.smooth.1.comp hc).sub contDiff_const
  have hz : ContDiff ℝ ∞ z := (D.bounds.smooth.2.comp hc).const_smul _
  have he : (fun x => D.h (R • x) - 1) = matrixField v := by
    funext x
    change asMatrix (D.w.g ((4:ℝ) • R • x)) - 1 = asMatrix (D.w.g ((4*R) • x) - eSym)
    rw [subtract,smul_smul]
  have he' : (fun x => R • D.l (R • x)) = matrixField z := by
    funext x
    change R • (4:ℝ) • asMatrix (D.w.k ((4:ℝ) • R • x)) =
      asMatrix ((4*R) • D.w.k ((4*R) • x))
    rw [smul_smul,smul_smul,map_smul,mul_comm R]
  rw [he,he',matrix_cNorm hv,matrix_cNorm hz]
  exact (add_le_add (Annulus.cNorm_le _ _ c.α v) (Annulus.cNorm_le _ _ c.α z)).trans
    (D.bounds.scaled m (4*R) (by linarith))

theorem cNorm_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K K' : Set X} (h : K ⊆ K') (m : ℕ) (u : X → E) :
    cNorm K m u ≤ cNorm K' m u :=
  Finset.sum_le_sum fun _ _ => iSup₂_le fun x hx => le_iSup₂_of_le x (h hx) le_rfl

theorem physical_shell (m : ℕ) :
    shellNorm D.h D.l m ≤ ENNReal.ofReal (p.W.Cm m / 4 * D.d.η.toReal) := by
  have hs : overlap ⊆ shellA := by
    rintro x ⟨hl,hu⟩
    exact ⟨by linarith,by linarith⟩
  have hh := scaled D m (R := 1) le_rfl
  simp only [one_smul,mul_one] at hh
  refine (add_le_add (cNorm_mono hs m _) (cNorm_mono hs m _)).trans (hh.trans_eq ?_)
  congr 1
  ring

private theorem zero (l : List X) : directional l (fun _ : X => (0:Matrix3)) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => funext x; rw [directional,ih]; simp

theorem split {u v : Field} (hi : EqOn u v {x | ‖x‖ < 3/4})
    (ho : EqOn u (fun _ => 0) {x | 1 < ‖x‖}) (m : ℕ) :
    cNorm overlap m u ≤ cNorm overlap m v + cNorm shell m u := by
  rw [cNorm,cNorm,cNorm,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => iSup₂_le fun x hx => ?_
  rcases lt_or_ge ‖x‖ (3/4) with hl|hl
  · have he := hi.eventuallyEq_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hl)
    rw [classicalPartial,(Sobolev.directional_congr he _).eq_of_nhds]
    exact le_trans (b := ⨆ y ∈ overlap, ‖classicalPartial α.val v y‖ₑ)
      (le_iSup₂_of_le x hx le_rfl) le_self_add
  rcases le_or_gt ‖x‖ 1 with hu|hu
  · exact le_trans (b := ⨆ y ∈ shell, ‖classicalPartial α.val u y‖ₑ)
      (le_iSup₂_of_le x (show x ∈ shell from ⟨hl,hu⟩) le_rfl) le_add_self
  have he := ho.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hu)
  rw [classicalPartial,(Sobolev.directional_congr he _).eq_of_nhds,zero,Pi.zero_apply,← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  exact zero_le

def overlapCost (p : Parameters S) (m : ℕ) := 2 * (p.W.Cm m / 4) + L p.cut m (p.W.Cm m)

theorem overlapCost_pos (p : Parameters S) (m : ℕ) : 0 < overlapCost p m := by
  unfold overlapCost
  linarith [L_ge p.cut m (p.W.Cm m),p.W.annular_pos m]

theorem both_shells (m : ℕ) :
    shellNorm D.h D.l m + shellNorm D.g D.k m ≤
      ENNReal.ofReal (overlapCost p m * D.d.η.toReal) := by
  have hg := split (u := fun x => D.g x - 1) (v := fun x => D.h x - 1)
    (fun _ hx => congrArg (· - 1) (D.inner (le_of_lt hx)).1)
    (fun _ hx => sub_eq_zero.mpr (D.outer (le_of_lt hx)).1) m
  have hk := split (u := D.k) (v := D.l) (fun _ hx => (D.inner (le_of_lt hx)).2)
    (fun _ hx => (D.outer (le_of_lt hx)).2) m
  have hu : shellNorm D.g D.k m ≤ shellNorm D.h D.l m + Annulus.annularNorm D.g D.k m :=
    (add_le_add hg hk).trans_eq (add_add_add_comm ..)
  have hp := physical_shell D m
  have hC := p.W.annular_pos m
  have hL := zero_le_one.trans (L_ge p.cut m (p.W.Cm m))
  refine (add_le_add hp (hu.trans (add_le_add hp (annular D m)))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold overlapCost
  congr 1
  ring

end Curvature.Initial.Cap
