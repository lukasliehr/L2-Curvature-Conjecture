import Curvature.Optical.NormalRays.Symbol.First

/-!
# Second derivatives on a time slice

Lemma `st:fd031-1:symbol-derivatives`. Test the derivative of each
gradient against a constant column, and differentiate the quotient
on the line through the point. In the momentum variable the formula
is used only on a neighbourhood disjoint from zero.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Space)
open Parabolic (spatialDeriv)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {B : NormalBounds} (D : NormalData B) (σ : Sign)

def Hpp (t : ℝ) (x p : Space) := fderiv ℝ (D.Hp σ t x) p
def Hpx (t : ℝ) (x p : Space) := fderiv ℝ (fun y => D.Hp σ t y p) x
def Hxp (t : ℝ) (x p : Space) := fderiv ℝ (D.Hx σ t x) p
def Hxx (t : ℝ) (x p : Space) := fderiv ℝ (fun y => D.Hx σ t y p) x

variable {t : ℝ} (ht : t ∈ Icc 0 B.L) (x : Space) {p : Space} (hp : p ≠ 0)

local notation "Q₀" => D.Q (t,x)
local notation "dQ" => spatialDeriv D.Q (t,x)
local notation "d₂Q" => spatialDeriv (spatialDeriv D.Q) (t,x)
local notation "r₀" => D.rho t x p

include ht hp

theorem Hpp_inner (u v : Space) :
    ⟪D.Hpp σ t x p u,v⟫ = -σ.val * (bilinear Q₀ v u / r₀ -
      bilinear Q₀ v p * bilinear Q₀ u p / r₀^3) := by
  have hr := D.rho_pos ht x hp
  have hd : DifferentiableAt ℝ (D.Hp σ t x) p :=
    ((D.Hp_smooth σ ht x hp).differentiableAt (by simp)).comp p
      (hasFDerivAt_prodMk_right x p).differentiableAt
  have hh : HasDerivAt (fun r : ℝ => bilinear Q₀ v (p + r • u)) (bilinear Q₀ v u) 0 :=
    ((innerSL ℝ v).comp (op Q₀)).hasFDerivAt.comp_hasDerivAt 0 (line p u)
  have ha := (hh.fun_div (D.rho_p ht x hp u) (by rw [zero_smul,add_zero]; exact hr.ne')).const_mul
    (-σ.val)
  simp only [zero_smul,add_zero] at ha
  have hn := (line p u).continuousAt.eventually_ne (show p + (0:ℝ) • u ≠ 0 by simpa using hp)
  exact ((line_inner hd u v).unique (ha.congr_of_eventuallyEq
    (hn.mono fun _ hy => D.Hp_inner σ ht x hy v))).trans (by field_simp)

theorem Hpx_inner (u v : Space) :
    ⟪D.Hpx σ t x p u,v⟫ = -σ.val * (bilinear (dQ u) v p / r₀ -
      bilinear Q₀ v p * bilinear (dQ u) p p / (2*r₀^3)) := by
  have hr := D.rho_pos ht x hp
  have hd : DifferentiableAt ℝ (fun y => D.Hp σ t y p) x :=
    ((D.Hp_smooth σ ht x hp).differentiableAt (by simp)).comp x (f := fun y => (y,p))
      (hasFDerivAt_prodMk_left x p).differentiableAt
  have hh : HasDerivAt (fun r : ℝ => bilinear (D.Q (t,x + r • u)) v p)
      (bilinear (dQ u) v p) 0 :=
    (testMatrix v p).hasFDerivAt.comp_hasDerivAt 0 (along D.smooth_Q ht x u)
  have ha := (hh.fun_div (D.rho_x ht x hp u) (by rw [zero_smul,add_zero]; exact hr.ne')).const_mul
    (-σ.val)
  simp only [zero_smul,add_zero] at ha
  exact ((line_inner hd u v).unique (ha.congr_of_eventuallyEq
    (.of_forall fun _ => D.Hp_inner σ ht _ hp v))).trans (by field_simp)

theorem Hxx_inner (u v : Space) :
    ⟪D.Hxx σ t x p u,v⟫ = -σ.val * (bilinear (d₂Q u v) p p / (2*r₀) -
      bilinear (dQ v) p p * bilinear (dQ u) p p / (4*r₀^3)) := by
  have hr := D.rho_pos ht x hp
  have hd : DifferentiableAt ℝ (fun y => D.Hx σ t y p) x :=
    ((D.Hx_smooth σ ht x hp).differentiableAt (by simp)).comp x (f := fun y => (y,p))
      (hasFDerivAt_prodMk_left x p).differentiableAt
  have hh : HasDerivAt (fun r : ℝ => bilinear (spatialDeriv D.Q (t,x + r • u) v) p p)
      (bilinear (d₂Q u v) p p) 0 :=
    (testMatrix p p).hasFDerivAt.comp_hasDerivAt 0 (along_first D.smooth_Q ht x u v)
  have ha := (hh.fun_div ((D.rho_x ht x hp u).const_mul 2)
    (by rw [zero_smul,add_zero]; exact mul_ne_zero two_ne_zero hr.ne')).const_mul (-σ.val)
  simp only [zero_smul,add_zero] at ha
  exact ((line_inner hd u v).unique (ha.congr_of_eventuallyEq
    (.of_forall fun _ => D.Hx_inner σ ht _ hp v))).trans (by field_simp; ring)

end Curvature.Optical.NormalData
