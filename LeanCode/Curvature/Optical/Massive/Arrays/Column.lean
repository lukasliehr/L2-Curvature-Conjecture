import Curvature.Optical.Massive.Arrays.Real

/-!
# Insertion of a real scalar along a fixed vector

The norm in the output Hilbert space is obtained by summing the
squared coefficients in an orthonormal basis. No extra factor depending
on the output dimension is necessary.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff)
open Sharp.ProductEnvelope (RealH)
open Sobolev (Hs L2Class)
open Sobolev.VectorDistribution (complexInjection realInjection L1Loc Test embedTest
  evaluate schwartz complexInjection_apply realInjection_apply)
open Initial.ForcedStrip (Norms.Represents)
open Optical.CutTrace (size)

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] {a b d B C : ℝ}

set_option maxHeartbeats 600000

namespace Bound

open Sharp.ProductEnvelope (scalar_enorm scalar_physical complex_ae)
open Initial.ForcedStrip

theorem scalar_size {f : X → ℝ} (ha : 0 ≤ a) (u : RealH a)
    (hu : ⇑(Hs.realPhysical ha u) =ᵐ[volume] f) :
    size a f = ‖u‖ₑ := by
  let v := Sharp.ProductEnvelope.scalar u
  have he : ⇑(Hs.physical ha v) =ᵐ[volume] fun x => (f x : ℂ) := by
    rw [show v = Sharp.ProductEnvelope.scalar u from rfl,scalar_physical]
    exact (complex_ae _).trans (hu.fun_comp Complex.ofReal)
  have hi := ((Lp.memLp (Hs.physical ha v)).ae_eq he).locallyIntegrable (by norm_num)
  have h : Norms.Represents (fun x => (f x : ℂ)) v := by
    refine ⟨hi,?_⟩
    rw [Sobolev.VectorDistribution.complexInjection_physical ha]
    exact congrArg L1Loc.injection (L1Loc.ext ((L1Loc.repr_ofFunction ℂ _).trans
      (he.trans (L1Loc.repr_ofFunction ℂ hi).symm)))
  exact h.size_eq.trans (scalar_enorm u)

theorem column {f : X → ℝ} (h : Bound a f B) (w : E) :
    Bound a (fun x => f x • w) (‖w‖ * B) := by
  have hm := h.mem
  obtain ⟨ha,u,hu,he⟩ := h
  let b := stdOrthonormalBasis ℝ E
  let F (x : X) := f x • w
  have hi : LocallyIntegrable F volume :=
    ((ContinuousLinearMap.toSpanSingleton ℝ w).comp_memLp' hm).locallyIntegrable (by norm_num)
  have hs (i) : size a (fun x => b.repr (F x) i) = ‖b.repr w i‖ₑ * ‖u‖ₑ := by
    rw [← enorm_smul]
    refine scalar_size ha (b.repr w i • u) ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (b.repr w i) (Hs.realPhysical ha u),he] with x hx hx'
    dsimp only [F]
    rw [hx,Pi.smul_apply,hx',map_smul,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  obtain ⟨v,hv,hn⟩ := CutTrace.realize_basis (a := a) b F hi
    (fun i => (hs i).trans_lt (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top))
  have heq : ‖v‖ ^ 2 = ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
    simp only [hs,mul_pow,← Finset.sum_mul] at hn
    have hh := congrArg ENNReal.toReal hn
    rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_sum] at hh
    · simp only [ENNReal.toReal_pow,toReal_enorm] at hh
      rw [← PiLp.norm_sq_eq_of_L2,b.repr.norm_map] at hh
      exact hh
    · intro i _
      finiteness
  have he₁ : ‖v‖ ≤ ‖w‖ * ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [heq,mul_pow])
  refine ⟨ha,v,he₁.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)),?_⟩
  have hh := (Sobolev.VectorDistribution.real_agreement ha _ v).mp hv.symm
  exact hh.symm.trans (L1Loc.repr_ofFunction ℝ hi)

end Bound
end Curvature.Optical.Massive.Arrays
