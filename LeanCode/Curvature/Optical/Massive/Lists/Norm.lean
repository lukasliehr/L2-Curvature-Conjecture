import Curvature.Optical.Massive.Lists.Sums
import Curvature.Sharp.Frame.Core

/-!
# Energy integrand of a compact list

The derivative is evaluated on the orthonormal directions given
by the triangular coframe of the heat plane. This choice is shared
by every tensor type and agrees exactly with its graph norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Graph
open Sharp (X)
open Sharp.Frame (Leaf ListSpace)
open Sharp.Frame.Leaf (Test)
open scoped Sharp.Frame.Leaf
open Sobolev (axis Complexified)
open Sobolev.Complexified (embed)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {K : ℝ} (L : Leaf K) {r : ℕ}

def direction (x : X) (a : Fin 2) := ∑ i, L.P.read x a i • axis i

theorem grad_sq (f : Test r) (x : X) :
    L.gradLength f x ^ 2 = ∑ a, ‖L.derivative f x (direction L x a)‖ ^ 2 := by
  rw [Leaf.gradLength,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : (∑ i, (L.P.read x a i : ℂ) • embed (L.derivative f x (axis i))) =
      embed (L.derivative f x (direction L x a)) := by
    simp only [direction,map_sum,map_smul,Complex.coe_smul]
  exact congrArg (fun z => z ^ 2) ((congrArg norm he).trans (embed.norm_map _))

theorem grad_mem (f : Test r) : MemLp (L.gradLength f) 2 L.P.μ := by
  let B := L.bundle r
  let v := B.testDeriv (L.test f)
  have hm := ((B.form_mem_iff L.P 2 v.val).mp (B.form_test_mem L.P 2 v)).2
  refine hm.ae_eq (.of_forall fun x => ?_)
  have he : v.val x = fun i => embed (L.derivative f x (axis i)) :=
    funext fun i => L.derivative_test f x i
  rw [he]
  rfl

def energy (f : Test r) (x : X) :=
  ‖f x‖ ^ 2 + ∑ a, ‖L.derivative f x (direction L x a)‖ ^ 2

theorem energy_eq (f : Test r) :
    energy L f = fun x => ‖f x‖ ^ 2 + ‖L.gradLength f x‖ ^ 2 := by
  funext x
  rw [energy,Real.norm_eq_abs,sq_abs,grad_sq]

theorem test_mem (f : Test r) : MemLp f 2 L.P.μ :=
  f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

theorem energy_integrable (f : Test r) : Integrable (energy L f) L.P.μ := by
  rw [energy_eq]
  exact ((memLp_two_iff_integrable_sq_norm (test_mem L f).1).mp (test_mem L f)).add
    ((memLp_two_iff_integrable_sq_norm (grad_mem L f).1).mp (grad_mem L f))

private theorem norm_sq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : X → E} (hf : MemLp f 2 L.P.μ) :
    (eLpNorm f 2 L.P.μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂L.P.μ := by
  rw [← Lp.norm_toLp f hf,Sums.square]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx)

theorem lift_energy (f : Test r) : ‖L.lift f‖ ^ 2 = ∫ x, energy L f x ∂L.P.μ := by
  rw [L.lift_norm,Leaf.testNorm,Real.sq_sqrt (by positivity),energy_eq,
    norm_sq_integral L (test_mem L f),norm_sq_integral L (grad_mem L f)]
  exact (integral_add ((memLp_two_iff_integrable_sq_norm (test_mem L f).1).mp (test_mem L f))
    ((memLp_two_iff_integrable_sq_norm (grad_mem L f).1).mp (grad_mem L f))).symm

end Curvature.Optical.Massive.Graph
