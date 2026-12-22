import Curvature.Sharp.Euclidean.Energy
import Curvature.Sobolev.ComplexTests

/-!
# Constant maps on real component energies

This is the real version of `Sharp.Energy.post` from
`Sharp/Lists/Weak.lean`. For `st:fm110-2:energy-space` both
the output and the continuous trace are in real L². An arbitrary
constant map commutes with the weak derivatives, so a constant
fibre constraint holds for all three derivatives as well.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab Cutoff RealEnergy)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs Gradient)
open Fourier.ProductL2 (slice_of_ae)

variable {s t : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (D : V →L[ℝ] W) (u : RealEnergy s V)

def post : RealEnergy s W := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  exact {
    pos := u.pos
    v := D ∘ u.v
    dt := D ∘ u.dt
    dx := fun z => WithLp.toLp 2 fun i => D (u.dx z i)
    v_measurable := D.continuous.comp_stronglyMeasurable u.v_measurable
    dt_measurable := D.continuous.comp_stronglyMeasurable u.dt_measurable
    dx_measurable := by
      have hc : Continuous (fun d : Gradient 2 V =>
          (WithLp.toLp 2 fun i => D (d i) : Gradient 2 W)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
          D.continuous.comp (PiLp.continuous_apply 2 _ i))
      exact hc.comp_stronglyMeasurable u.dx_measurable
    v_mem := D.comp_memLp' u.v_mem
    dt_mem := D.comp_memLp' u.dt_mem
    dx_mem := memLp_piLp_iff.mpr fun i => D.comp_memLp' (u.dx_mem.eval_piLp i)
    time_weak := u.time_weak.postcomp D
    space_weak := fun i => (u.space_weak i).postcomp D }

theorem post_value (ht : t ∈ Icc 0 s) :
    (post D u).value t = D.compLpL 2 volume (u.value t) := by
  refine (post D u).value_unique
    ((D.compLpL 2 volume).continuous.comp_continuousOn u.value_continuous) ?_ ht
  filter_upwards [u.value_joint] with t he
  refine (slice_of_ae (v := D.compLpL 2 volume (u.value t)) ?_).symm
  exact ((D.coeFn_compLpL _).trans (he.fun_comp D)).symm

theorem post_dx (z : ℝ × X) : ‖(post D u).dx z‖ ≤ ‖D‖ * ‖u.dx z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq,mul_pow,Sobolev.gradient_norm_sq,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm (u.dx z i)) 2).trans_eq (mul_pow _ _ 2)

theorem post_bulk :
    eLpNorm (post D u).dt 2 (slab s) + eLpNorm (post D u).dx 2 (slab s) +
        eLpNorm (post D u).v 2 (slab s) ≤
    ENNReal.ofReal ‖D‖ * (eLpNorm u.dt 2 (slab s) + eLpNorm u.dx 2 (slab s) +
        eLpNorm u.v 2 (slab s)) := by
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => D.le_opNorm (u.dt z)) _)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (post_dx D u)) _))
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => D.le_opNorm (u.v z)) _)

variable (P : V →L[ℝ] V) (hp : P ∘ u.v =ᵐ[slab s] u.v)

include hp

theorem derivatives_fixed : P ∘ u.dt =ᵐ[slab s] u.dt ∧
    ∀ᵐ z ∂slab s, ∀ i, P (u.dx z i) = u.dx z i := by
  obtain ⟨ht,hx⟩ := (post P u).unique u hp
  exact ⟨ht,hx.mono fun _ hz i => congrArg (fun w : Gradient 2 V => w i) hz⟩

theorem value_fixed (ht : t ∈ Icc 0 s) : ∀ᵐ x ∂volume, P (u.value t x) = u.value t x := by
  have hh : P.compLpL 2 volume (u.value t) = u.value t :=
    (post_value P u ht).symm.trans (Sharp.RealEnergy.value_congr
      (f := post P u) (g := u) hp ht)
  have he := P.coeFn_compLpL (u.value t)
  rw [hh] at he
  exact he.symm

end Curvature.Optical.Massive.EnergySpace
