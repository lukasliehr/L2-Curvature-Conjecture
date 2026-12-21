import Curvature.Initial.InverseJets.Coordinates

/-!
# Splitting the mixed jet of the implicit argument

For `st:fd057-1:inverse-jets`, the only parameter component
comes from the affine projection. Its higher derivatives vanish.
All variations of the unknown are in the single time slot.
-/

open Filter Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.InverseJets
open Parabolic.Graph (Plane Ambient horizontal vertical)
open Sobolev (axis)

variable {n : ℕ} {x : Source} {G : Source → Ambient} {R : Source → ℝ} {L C : ℝ}

def pack : Ambient →L[ℝ] Target :=
  (ContinuousLinearMap.inr ℝ Plane (ℝ × Plane)).comp (vertical.prod horizontal)

def affine : Source →L[ℝ] Target :=
  (ContinuousLinearMap.inl ℝ Plane (ℝ × Plane)).comp
    (ContinuousLinearMap.snd ℝ Ambient Plane)

def time : ℝ →L[ℝ] Target :=
  (ContinuousLinearMap.inr ℝ Plane (ℝ × Plane)).comp
    (ContinuousLinearMap.inl ℝ ℝ Plane)

def base (G : Source → Ambient) : Source → Target :=
  (affine : Source → Target) + (pack ∘ G)

def arguments (G : Source → Ambient) (R : Source → ℝ) : Source → Target :=
  base G + (time ∘ R)

theorem arguments_apply (G : Source → Ambient) (R : Source → ℝ) (x : Source) :
    arguments G R x = (x.2,vertical (G x) + R x,horizontal (G x)) := by
  change ((x.2,0) : Target) + (0,vertical (G x),horizontal (G x)) + (0,R x,0) = _
  simp

def jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Source → F) (x : Source) (w : Fin n → Letter) :=
  iteratedFDeriv ℝ n f x (direction ∘ w)

theorem base_smooth (hG : ContDiffAt ℝ n G x) : ContDiffAt ℝ n (base G) x :=
  affine.contDiff.contDiffAt.add (pack.contDiff.contDiffAt.comp x hG)

theorem arguments_smooth (hG : ContDiffAt ℝ n G x) (hR : ContDiffAt ℝ n R x) :
    ContDiffAt ℝ n (arguments G R) x :=
  (base_smooth hG).add (time.contDiff.contDiffAt.comp x hR)

theorem jet_base (hG : ContDiffAt ℝ n G x) (w : Fin n → Letter) :
    jet (base G) x w = jet affine x w + pack (jet G x w) := by
  rw [jet,base,iteratedFDeriv_add_apply affine.contDiff.contDiffAt
    (pack.contDiff.contDiffAt.comp x hG),pack.iteratedFDeriv_comp_left hG le_rfl]
  rfl

theorem jet_arguments (hG : ContDiffAt ℝ n G x) (hR : ContDiffAt ℝ n R x)
    (w : Fin n → Letter) :
    jet (arguments G R) x w = jet (base G) x w + time (jet R x w) := by
  rw [jet,arguments,iteratedFDeriv_add_apply (base_smooth hG)
    (time.contDiff.contDiffAt.comp x hR),time.iteratedFDeriv_comp_left hR le_rfl]
  rfl

theorem affine_higher (hn : 2 ≤ n) (x : Source) (w : Fin n → Letter) :
    jet affine x w = 0 := by
  suffices hh : iteratedFDeriv ℝ n affine x = 0 by rw [jet,hh]; rfl
  cases n with
  | zero => omega
  | succ m =>
    rw [← norm_eq_zero,← norm_iteratedFDeriv_fderiv,show fderiv ℝ affine =
        fun _ => affine by funext t; exact affine.hasFDerivAt.fderiv,
      iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]
    exact norm_zero

theorem affine_first (hn : 0 < n) (x : Source) (w : Fin n → Letter) :
    ‖jet affine x w‖ ≤ 1 ∧ charged (jet affine x w) ≤ weight w := by
  by_cases he : n = 1
  · subst n
    rw [jet,iteratedFDeriv_one_apply,affine.hasFDerivAt.fderiv,Function.comp_apply,
      weight,Fin.sum_univ_one]
    cases hw : w 0 with
    | inl i =>
      change ‖(0 : Target)‖ ≤ 1 ∧ charged 0 ≤ 0
      simp [charged]
    | inr i =>
      change ‖((axis i,0) : Target)‖ ≤ 1 ∧ charged ((axis i,0) : Target) ≤ 1
      simp [charged,Prod.norm_def]
      split <;> decide
  · rw [affine_higher (by omega)]
    simp [charged]

theorem arguments_charge (hn : 0 < n) (hG : ContDiffAt ℝ n G x)
    (hR : ContDiffAt ℝ n R x) (w : Fin n → Letter) :
    charged (jet (arguments G R) x w) ≤ weight w := by
  have he : (jet (arguments G R) x w).1 = (jet affine x w).1 := by
    rw [jet_arguments hG hR,jet_base hG]
    change (jet affine x w).1 + 0 + 0 = _
    simp
  unfold charged
  rw [he]
  exact (affine_first hn _ _).2

def baseCost (L : ℝ) := 1 + ‖pack‖ * L

def argumentCost (L C : ℝ) := baseCost L + ‖time‖ * C

theorem base_bound (hn : 0 < n) (hG : ContDiffAt ℝ n G x)
    {w : Fin n → Letter} (hv : ‖jet G x w‖ ≤ L) :
    ‖jet (base G) x w‖ ≤ baseCost L := by
  rw [jet_base hG]
  exact (norm_add_le ..).trans (add_le_add (affine_first hn _ _).1
    ((pack.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))))

theorem arguments_bound (hn : 0 < n) (hG : ContDiffAt ℝ n G x)
    (hR : ContDiffAt ℝ n R x) {w : Fin n → Letter}
    (hv : ‖jet G x w‖ ≤ L) (hr : |jet R x w| ≤ C) :
    ‖jet (arguments G R) x w‖ ≤ argumentCost L C := by
  rw [jet_arguments hG hR]
  exact (norm_add_le ..).trans (add_le_add (base_bound hn hG hv)
    ((time.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))))

end Curvature.Initial.InverseJets
