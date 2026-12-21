import Curvature.Einstein.Spacetime
import Curvature.Einstein.Harmonic
import Curvature.Einstein.Frozen.Rows

/-!
# The lower-order correction for local harmonic functions

The frozen source inserts the negative of its argument in the velocity
row. Subtracting that source from the lower matrix therefore adds the
contracted Christoffel term on the left of the velocity equation.

See `st:einstein-b:local-linear`.
-/

open Filter Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.LocalWave

open Sobolev (axis Domain)
open Frozen (State component)
open Wave (Eucl Operator Point)

def initial (y : Domain 3) : State 4 :=
  Frozen.pack (point 0 y) (axis 0) (fun j => axis j.succ)

theorem initial_smooth : ContDiff ℝ ∞ initial := by
  have hc : ContDiff ℝ ∞ (fun y : Domain 3 => point 0 y) :=
    spacetime.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hw : ContDiff ℝ ∞ (fun _ : Domain 3 => ((axis 0,fun j : Fin 3 => axis j.succ) : X × (Fin 3 → X))) :=
    contDiff_const
  exact (Frozen.packL 4).contDiff.comp (hc.prodMk hw)

def sourceL : X →L[ℝ] State 4 :=
  (Frozen.packL 4).comp ((0 : X →L[ℝ] X).prod
    ((-ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] Fin 3 → X)))

theorem sourceL_apply (z : X) : sourceL z = Frozen.source z := rfl

/-- The state entries W_λ are the velocity and the three spatial rows. -/
def correction (g : X → Sym 4) (x : X) : State 4 →L[ℝ] X :=
  ∑ a, ∑ b, ∑ k, ((g x).val⁻¹ a b * christoffel (g x) (jet g x) k a b) •
    component k.succ

def lower (g : X → Sym 4) (x : X) : Operator 20 :=
  Frozen.B 4 - sourceL.comp (correction g x)

variable {g : X → Sym 4} {D : Set X}

theorem correction_smooth (ho : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular) :
    ContDiffOn ℝ ∞ (correction g) D :=
  ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun k _ =>
    ((inverse_entry hg hd a b).mul (christoffel_smooth ho hg hd k a b)).smul contDiffOn_const

theorem lower_smooth (ho : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular) :
    ContDiffOn ℝ ∞ (lower g) D :=
  contDiffOn_const.sub (contDiffOn_const.clm_comp (correction_smooth ho hg hd))

theorem correction_apply (g : X → Sym 4) (x : X) (U : State 4) (μ : Fin 4) :
    correction g x U μ = ∑ a, ∑ b, (g x).val⁻¹ a b *
      ∑ k, christoffel (g x) (jet g x) k a b * (component k.succ U) μ := by
  simp only [correction, sum_apply, smul_apply, Frozen.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum,mul_assoc]

theorem corrected_iff (g : X → Sym 4) (x : X) (U : State 4) (dU : Fin 4 → State 4) :
    Frozen.A₀ 4 (g x).val (dU 0) + (∑ j, Frozen.A 4 (g x).val j (dU j.succ)) + lower g x U = 0 ↔
      Frozen.firstOrder (g x).val U dU = Frozen.source (correction g x U) := by
  rw [lower, sub_apply, ContinuousLinearMap.comp_apply, sourceL_apply,
    ← add_sub_assoc, sub_eq_zero]
  rfl

/-- Cartesian derivatives on the open spacetime domain. -/
def Dₐ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin 4) (f : X → E) (x : X) := fderiv ℝ f x (axis a)

def Z (V : X → State 4) (x : X) := component 0 (V x)
def W (V : X → State 4) (k : Fin 4) (x : X) := component k.succ (V x)

end Curvature.Einstein.LocalWave
