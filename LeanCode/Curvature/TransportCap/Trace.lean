import Curvature.Optical.AngularGeometry.Contract
import Curvature.Optical.AngularGeometry.CurvatureVariation
import Curvature.Optical.AngularGeometry.Transport

/-!
# Traces of screen forms along the slab

For the transport of the null expansion in Definition `st:fm139-1:transport-data`. In a chart the
covariant derivative commutes with the metric trace of a screen form, and the outgoing curvature
`α` has the trace `Ric(L,L)`. The normal directions do not contribute, since a screen form is
annihilated by `T` and `N`.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.TransportCap.Trace

open Optical.AngularGeometry Optical.AngularGeometry.LocalOptics
open Chart (Form Lin)

section Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {j : Jet V}

/-- The trace of a form with both slots projected to the screen. -/
theorem trace_project (hj : j.Laws) (B : Form V) : trace j.g (B.bilinearComp j.proj j.proj) =
    trace j.g B + B j.T j.T - B j.N j.N := by
  let e (a) : V := finBasis ℝ V a
  let z (a) : V := j.g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap
  have hl (N : V) (b : V →L[ℝ] ℝ) : ∑ a, j.g (e a) N * b (z a) = b N :=
    trace_left hj.invertible hj.symm N b
  have hr (N : V) (b : V →L[ℝ] ℝ) : ∑ a, j.g (z a) N * b (e a) = b N :=
    trace_right hj.invertible N b
  have h (a) : B (j.proj (e a)) (j.proj (z a)) = B (e a) (z a) + j.g (z a) j.T * B (e a) j.T -
      j.g (z a) j.N * B (e a) j.N + (j.g (e a) j.T * B j.T (z a) +
        j.g (e a) j.T * j.g (z a) j.T * B j.T j.T -
        j.g (e a) j.T * j.g (z a) j.N * B j.T j.N) - (j.g (e a) j.N * B j.N (z a) +
        j.g (e a) j.N * j.g (z a) j.T * B j.N j.T -
        j.g (e a) j.N * j.g (z a) j.N * B j.N j.N) := by
    simp only [Jet.proj_apply,map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
    ring
  have r1 : ∑ a, j.g (z a) j.T * B (e a) j.T = B j.T j.T := hr j.T (B.flip j.T)
  have r2 : ∑ a, j.g (z a) j.N * B (e a) j.N = B j.N j.N := hr j.N (B.flip j.N)
  have r3 : ∑ a, j.g (e a) j.T * j.g (z a) j.T = -1 := (hl j.T (j.g.flip j.T)).trans hj.TT
  have r4 : ∑ a, j.g (e a) j.T * j.g (z a) j.N = 0 := (hl j.T (j.g.flip j.N)).trans hj.TN
  have r5 : ∑ a, j.g (e a) j.N * j.g (z a) j.T = 0 := (hl j.N (j.g.flip j.T)).trans hj.NT
  have r6 : ∑ a, j.g (e a) j.N * j.g (z a) j.N = 1 := (hl j.N (j.g.flip j.N)).trans hj.NN
  change ∑ a, B (j.proj (e a)) (j.proj (z a)) = ∑ a, B (e a) (z a) + _ - _
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hl,r1,r2,r3,r4,r5,r6]
  ring

end Jet

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ}
    {A : V × Θ → Form V}

/-- The dual vectors of the fixed basis. -/
def dual (P : LocalOptics V Θ) (a : Fin (finrank ℝ V)) (q : V × Θ) : V :=
  (P.g q.1).inverse ((finBasis ℝ V).coord a).toContinuousLinearMap

theorem dual_smooth (a) : P.Smooth (dual P a) :=
  Patch.Smooth.lift (a := fun z => (P.g z).inverse ((finBasis ℝ V).coord a).toContinuousLinearMap)
    (P.toLocalMetric.smooth_inverse.clm_apply contDiffOn_const)

omit [CompleteSpace V] in
theorem dual_pair (hq : q ∈ P.R) (a) (X : V) :
    P.g q.1 (dual P a q) X = (finBasis ℝ V).coord a X := by
  rw [dual,(P.invertible _ hq.1).self_apply_inverse]
  rfl

/-- The derivative of the dual vectors, by metric compatibility. -/
theorem dual_cov (hq : q ∈ P.R) (a) (X : V) : P.cov (dual P a) q X =
    -∑ b, (finBasis ℝ V).coord a (P.Γ q.1 X (finBasis ℝ V b)) • dual P b q := by
  have h (b) : P.g q.1 (finBasis ℝ V b) (P.cov (dual P a) q X) =
      -(finBasis ℝ V).coord a (P.Γ q.1 X (finBasis ℝ V b)) := by
    have h1 := LocalMetric.compatible (P := P.toLocalMetric) (dual_smooth a)
      (Patch.Smooth.const (finBasis ℝ V b)) hq X
    have h2 : P.toLocalMetric.D (fun q => P.g q.1 (dual P a q) (finBasis ℝ V b)) q = 0 := by
      rw [LocalMetric.D,Patch.D_congr (f' := fun _ => (finBasis ℝ V).coord a (finBasis ℝ V b))
        (fun w hw => dual_pair hw a _) hq,Patch.D_const]
    rw [h2,zero_apply,LocalMetric.cov_const,dual_pair hq,P.symm _ hq.1] at h1
    linarith
  have h3 := sum_dual (P.invertible _ hq.1) (P.symm _ hq.1) (P.cov (dual P a) q X)
  rw [← h3]
  simp only [h,neg_smul,Finset.sum_neg_distrib]
  rfl

/-- The covariant derivative of a form field in a direction. -/
def slope (P : LocalOptics V Θ) (A : V × Θ → Form V) (q : V × Θ) (X : V) : Form V :=
  untwo (P.toLocalMetric.covT (fun q => two (A q)) q X)

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
theorem slope_eval (hA : P.Smooth A) {Y Z : V × Θ → V} (hY : P.Smooth Y) (hZ : P.Smooth Z)
    (hq : q ∈ P.R) (X : V) : P.D (fun q => A q (Y q) (Z q)) q X = slope P A q X (Y q) (Z q) +
      A q (P.cov Y q X) (Z q) + A q (Y q) (P.cov Z q X) := by
  rw [eval_two hA hY hZ hq X,slope,untwo_apply]

omit [FiniteDimensional ℝ V] in
/-- The normal components of the covariant derivative of a screen form vanish. -/
theorem slope_normal (hA : P.Screen fun q => two (A q)) {Y : V × Θ → V} (hY : P.Smooth Y)
    (hp : ∀ q ∈ P.R, P.proj q (Y q) = 0) (hq : q ∈ P.R) (X : V) :
    slope P A q X (Y q) (Y q) = 0 := by
  have hr (Z : V) : A q Z (Y q) = 0 := by rw [← hA.right hq,hp q hq,map_zero]
  have hl (w : V × Θ) (hw : w ∈ P.R) (Z : V) : A w (Y w) Z = 0 := by
    rw [← hA.left hw,hp w hw,map_zero,zero_apply]
  have h := slope_eval hA.smooth_two hY hY hq X
  have h0 : P.D (fun q => A q (Y q) (Y q)) q = 0 := by
    rw [LocalOptics.D,Patch.D_congr (f' := fun _ => (0:ℝ)) (fun w hw => hl w hw _) hq,
      Patch.D_const]
  rw [h0,hr,hl q hq,zero_apply] at h
  linarith

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
theorem slope_project (hA : P.Screen fun q => two (A q)) (hq : q ∈ P.R) (X : V) :
    P.DP₂ A q X = (slope P A q X).bilinearComp (P.proj q) (P.proj q) := by
  ext Y Z
  rw [DP₂,untwo_apply,DP_eq hA hq,pull_apply,ContinuousLinearMap.bilinearComp_apply,slope,
    untwo_apply]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- The trace of the projected derivative is the trace of the full covariant derivative. -/
theorem slope_trace (hA : P.Screen fun q => two (A q)) (hq : q ∈ P.R) (X : V) :
    trace (P.g q.1) (P.DP₂ A q X) = trace (P.g q.1) (slope P A q X) := by
  have hT : slope P A q X (P.T q.1) (P.T q.1) = 0 :=
    slope_normal hA smooth_Tq (fun q hq => proj_T hq) hq X
  have hN : slope P A q X (P.N q) (P.N q) = 0 :=
    slope_normal hA smooth_N (fun q hq => proj_N hq) hq X
  have hp := trace_project (laws hq) (slope P A q X)
  change trace (P.g q.1) ((slope P A q X).bilinearComp (P.proj q) (P.proj q)) =
    trace (P.g q.1) (slope P A q X) + slope P A q X (P.T q.1) (P.T q.1) -
      slope P A q X (P.N q) (P.N q) at hp
  rw [slope_project hA hq,hp,hT,hN,add_zero,sub_zero]

/-- The connection terms in the derivative of a trace cancel. -/
theorem connection_sum (hq : q ∈ P.R) (C : Form V) (X : V) :
    ∑ a, C (finBasis ℝ V a) (P.cov (dual P a) q X) =
      -∑ a, C (P.Γ q.1 X (finBasis ℝ V a)) (dual P a q) := by
  have h1 (b) : C (P.Γ q.1 X (finBasis ℝ V b)) (dual P b q) = ∑ a,
      (finBasis ℝ V).coord a (P.Γ q.1 X (finBasis ℝ V b)) * C (finBasis ℝ V a) (dual P b q) := by
    conv_lhs => rw [← (finBasis ℝ V).sum_repr (P.Γ q.1 X (finBasis ℝ V b))]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    rfl
  simp only [dual_cov hq,map_neg,map_sum,map_smul,smul_eq_mul,Finset.sum_neg_distrib,h1]
  rw [Finset.sum_comm]

theorem trace_smooth (hA : P.Smooth A) : P.Smooth fun q => trace (P.g q.1) (A q) :=
  Patch.Smooth.sum (φ := fun a q => A q (finBasis ℝ V a) (dual P a q)) fun a _ =>
    (hA.at (finBasis ℝ V a)).apply (dual_smooth a)

/-- The derivative of the trace of a screen form is the trace of its projected derivative. -/
theorem trace_derivative (hA : P.Screen fun q => two (A q)) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => trace (P.g q.1) (A q)) q X = trace (P.g q.1) (P.DP₂ A q X) := by
  have hA2 : P.Smooth A := hA.smooth_two
  let f (a : Fin (finrank ℝ V)) (q : V × Θ) : ℝ := A q (finBasis ℝ V a) (dual P a q)
  have hf (a) : P.Smooth (f a) := (hA2.at (finBasis ℝ V a)).apply (dual_smooth a)
  have hd : HasFDerivWithinAt (fun z => ∑ a, f a (z,q.2)) (∑ a, P.D (f a) q) P.S q.1 :=
    HasFDerivWithinAt.fun_sum fun a _ => (hf a).hasD hq
  have h1 : P.D (fun q => trace (P.g q.1) (A q)) q = ∑ a, P.D (f a) q := Patch.D_eq_of hq hd
  have ht (a) : P.D (f a) q X = slope P A q X (finBasis ℝ V a) (dual P a q) +
      A q (P.Γ q.1 X (finBasis ℝ V a)) (dual P a q) +
        A q (finBasis ℝ V a) (P.cov (dual P a) q X) := by
    have h := slope_eval hA2 (Patch.Smooth.const (finBasis ℝ V a)) (dual_smooth a) hq X
    rwa [LocalMetric.cov_const] at h
  rw [h1,sum_apply,slope_trace hA hq]
  simp only [ht,Finset.sum_add_distrib,connection_sum hq]
  exact add_neg_cancel_right _ _

/-- The outgoing curvature has the trace `Ric(L,L)`. -/
theorem trace_alpha (hq : q ∈ P.R) :
    trace (P.g q.1) (P.alpha q) = P.ricci q.1 (P.L q) (P.L q) := by
  have hz : q.1 ∈ P.toPatch.K := hq.1
  let B : Form V := (ContinuousLinearMap.compL ℝ V V ℝ ((P.g q.1).flip (P.L q))).comp
    (P.Rop q.1 (P.L q))
  have hB (X Y : V) : B X Y = P.four q.1 (P.L q) X (P.L q) Y := rfl
  have hLL (Y Z : V) : P.four q.1 (P.L q) (P.L q) Y Z = 0 := by
    have h := P.four_swap_first q.1 (P.L q) (P.L q) Y Z
    linarith
  have hLL' (Y Z : V) : P.four q.1 Y Z (P.L q) (P.L q) = 0 := by
    have h := LocalMetric.four_swap_last (P := P.toLocalMetric) hz Y Z (P.L q) (P.L q)
    linarith
  have hN : B (P.N q) (P.N q) = B (P.T q.1) (P.T q.1) := by
    have h : P.N q = P.L q - P.T q.1 := rfl
    have h1 (Y : V) : B (P.L q) Y = 0 := hLL _ _
    have h2 (X : V) : B X (P.L q) = 0 := hLL' _ _
    rw [h,map_sub,map_sub,sub_apply,sub_apply,h1,h1,h2]
    ring
  have hp := trace_project (laws hq) B
  change trace (P.g q.1) (P.alpha q) = trace (P.g q.1) B + B (P.T q.1) (P.T q.1) -
    B (P.N q) (P.N q) at hp
  rw [hp,hN,add_sub_cancel_right]
  have ht : P.ricci q.1 (P.L q) (P.L q) =
      ∑ a, (finBasis ℝ V).coord a (P.Rop q.1 (finBasis ℝ V a) (P.L q) (P.L q)) := by
    rw [LocalMetric.ricci,LinearMap.trace_eq_matrix_trace ℝ (finBasis ℝ V)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
    rfl
  rw [ht]
  refine Finset.sum_congr rfl fun a _ => ?_
  change P.four q.1 (P.L q) (finBasis ℝ V a) (P.L q) (dual P a q) = _
  rw [P.four_swap_first,LocalMetric.four_swap_last (P := P.toLocalMetric) hz,neg_neg,
    ← dual_pair hq a,P.symm _ hq.1]
  rfl

/-- The null expansion in a chart. -/
theorem expansion (hv : ∀ z ∈ P.interiorSet, Chart.ricci P.g z = 0) (hq : q ∈ P.R) :
    P.D (fun q => trace (P.g q.1) (P.jet q).chi) q (P.L q) =
      -trace (P.g q.1) (P.mul q (P.jet q).chi (P.jet q).chi) -
        (P.jet q).d * trace (P.g q.1) (P.jet q).chi := by
  have ha : trace (P.g q.1) (P.alpha q) = 0 :=
    (trace_alpha hq).trans (LocalMetric.ricci_zero (P := P.toLocalMetric) hv hq.1 _ _)
  rw [trace_derivative screen_chi hq,riccati hq]
  have hs (A B C : Form V) (r : ℝ) : trace (P.g q.1) (-A - r • B - C) =
      -trace (P.g q.1) A - r * trace (P.g q.1) B - trace (P.g q.1) C := by
    simp only [trace,sub_apply,neg_apply,smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      Finset.sum_neg_distrib,Finset.mul_sum]
  rw [hs,ha,sub_zero]

end Curvature.TransportCap.Trace
