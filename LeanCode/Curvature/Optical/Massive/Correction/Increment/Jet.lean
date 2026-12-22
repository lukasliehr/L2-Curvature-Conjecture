import Curvature.Optical.Massive.Commutator

/-!
# Differentiating the corrected coefficients on a fixed spatial jet

A fixed value and two fixed coordinate derivatives suffice. The
time derivative of each torsion entry cancels at the coefficient
level, leaving only products of the undifferentiated optical data.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X)
open Sobolev (Gradient)
open CutTrace (Base Pair entry first second source)
open Commutator (connection K Q twist frame_time connection_time)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M) {z : Base}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (D : Block W)

local notation "U" => ClosedData.cylinder 0 s X

def zeta (z : Base) : X := WithLp.toLp 2 fun i => first H H.zeta i z

def remainder (i : Pair) (z : Base) :=
  connection H i z -
    ((if i = 0 then zeta H z 1 else 0) - (if i = 1 then zeta H z 0 else 0))

def residual (i : Pair) (z : Base) :=
  (if i = 0 then H.n z * source H 1 z else 0) -
    (if i = 1 then H.n z * source H 0 z else 0)

def covariant (i : Pair) (w : W) (p : Gradient 2 W) (z : Base) :=
  (∑ j, entry H i j z • p j) + connection H i z • D.S w

def corrected (i : Pair) (w : W) (p : Gradient 2 W) (z : Base) :=
  (∑ j, entry H i j z • p j) + remainder H i z • D.S w

def rate (i : Pair) (w : W) (p : Gradient 2 W) (z : Base) :=
  -(∑ k, K H i k z • covariant H D k w p z) + residual H i z • D.S w

theorem first_time (hz : z ∈ U) (i : Pair) :
    HasDerivWithinAt (fun r => zeta H (r,z.2) i) (first H (H.Dt H.zeta) i z) (Icc 0 s) z.1 := by
  have he := Commutator.entry_time H H.zeta_smooth hz.1 z.2 Fin.elim0 (fun _ => i)
  simp only [Tensor.oneForm_component] at he
  exact he

theorem remainder_time (hz : z ∈ U) (i : Pair) :
    HasDerivWithinAt (fun r => remainder H i (r,z.2))
      (-(∑ k, K H i k z * connection H k z) + residual H i z) (Icc 0 s) z.1 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · simp only [remainder, if_pos, zero_ne_one, if_false, sub_zero]
    refine ((connection_time H hz 0).sub (first_time H hz 1)).congr_deriv ?_
    simp only [twist, Q, residual, if_pos, zero_ne_one, if_false, sub_zero,
      CutTrace.torsion_source H hz]
    ring
  simp only [remainder, if_pos, one_ne_zero, if_false, zero_sub, sub_neg_eq_add]
  refine ((connection_time H hz 1).add (first_time H hz 0)).congr_deriv ?_
  simp only [twist, Q, residual, if_pos, one_ne_zero, if_false, zero_sub,
    CutTrace.torsion_source H hz]
  ring

theorem corrected_time (hz : z ∈ U) (i : Pair) (w : W) (p : Gradient 2 W) :
    HasDerivWithinAt (fun t => corrected H D i w p (t,z.2))
      (rate H D i w p z) (Icc 0 s) z.1 := by
  have he (j) := (frame_time H hz i j).smul_const (p j)
  have hc := (remainder_time H hz i).smul_const (D.S w)
  simp only [corrected, Fin.sum_univ_two]
  refine (((he 0).add (he 1)).add hc).congr_deriv ?_
  simp only [rate, covariant, Fin.sum_univ_two, neg_smul,add_smul,smul_add,mul_smul]
  abel

theorem first_smooth (i : Pair) : ContDiffOn ℝ ∞ (fun z => zeta H z i) U := by
  have he := Commutator.smooth_entry H H.zeta_smooth Fin.elim0 (fun _ => i)
  simp only [Tensor.oneForm_component] at he
  exact he

theorem remainder_smooth (i : Pair) : ContDiffOn ℝ ∞ (remainder H i) U := by
  refine (Commutator.connection_smooth H i).sub (ContDiffOn.sub ?_ ?_)
  · by_cases hi : i = 0
    · simpa only [if_pos hi] using (first_smooth H 1)
    simp only [if_neg hi]
    exact contDiffOn_const
  by_cases hi : i = 1
  · simpa only [if_pos hi] using (first_smooth H 0)
  simp only [if_neg hi]
  exact contDiffOn_const

theorem residual_smooth (i : Pair) : ContDiffOn ℝ ∞ (residual H i) U := by
  let J := Time.Domain.closedInterval H.d.lt
  have hd := SectionCurl.Commutator.D_smooth (J := J) SectionCurl.Commutator.T
    (remainder_smooth H i)
  have he : ContDiffOn ℝ ∞ (fun z => ∑ k, K H i k z * connection H k z) U :=
    ContDiffOn.sum fun k _ => (Commutator.K_smooth H i k).mul (Commutator.connection_smooth H k)
  refine (hd.add he).congr fun z hz => ?_
  have hu := J.uniqueDiff _ hz.1
  have ht := SectionCurl.Commutator.D_time (J := J) (remainder_smooth H i) hz
  rw [(ht.derivWithin hu).symm.trans ((remainder_time H hz i).derivWithin hu)]
  ring

theorem rate_smooth (i : Pair) (w : W) (p : Gradient 2 W) :
    ContDiffOn ℝ ∞ (rate H D i w p) U := by
  have h (k : Pair) : ContDiffOn ℝ ∞ (covariant H D k w p) U :=
    (ContDiffOn.sum fun j _ => (CutTrace.entry_smooth H k j).smul contDiffOn_const).add
      ((Commutator.connection_smooth H k).smul contDiffOn_const)
  exact (ContDiffOn.sum fun k _ => (Commutator.K_smooth H i k).smul (h k)).neg.add
    ((residual_smooth H i).smul contDiffOn_const)

end Curvature.Optical.Massive.Correction.Increment
