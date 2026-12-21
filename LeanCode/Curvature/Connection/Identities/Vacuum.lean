import Curvature.Connection.Identities.Momentum
import Curvature.Geometry.Current.Product
import Curvature.Geometry.RicciFrames

/-!
# Momentum from the mixed Ricci contraction

For Lemma 37.7 (`st:fm040-1:momentum`), contract Cartan's identity
once. The derivative of the maximal trace vanishes and the two
rotations of the traced slots cancel. The calculation uses the same
full tangent fibre at either time face.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem ricci_trace_F (p : M) (μ ν : Fin 4) :
    C.metric.ricciValue p (C.e μ p) (C.e ν p) = ∑ i, C.F i μ p i ν := by
  rw [(C.metric.toSmoothMetric.signed_traces (b := C.frame p) sign_mul (C.gram p)).1]
  exact Finset.sum_congr rfl fun i _ =>
    (C.Fform_entry p (C.e i p) (C.e μ p) i ν).symm

theorem temporal_diagonal_F (p : M) (μ ν : Fin 4) : C.F μ ν p 0 0 = 0 := by
  have hh := C.metric.four_swap_last (C.e μ p) (C.e ν p) (C.e 0 p) (C.e 0 p)
  rw [F,C.Fform_entry,sign_zero,neg_one_mul]
  linarith

theorem trace_derivative (p : M) (v : TangentSpace I p) :
    ∑ i, mvfderiv I (C.k i i) p v = 0 := by
  have h := (Current.derivative_sum (f := fun i => C.k i i)
    (fun i => (C.smooth_k i i).mdifferentiable p) v).2
  rw [funext C.trace_zero,mvfderiv_const,zero_apply] at h
  exact h.symm

private theorem comm_boost (p : M) (i j k : Fin 3) :
    comm (C.A i.succ p) (C.A j.succ p) k.succ 0 =
      -(∑ l, C.r i p k l * C.k j l p) + ∑ l, C.r j p k l * C.k i l p := by
  have he (m : Fin 3) : C.A m.succ p 0 0 = 0 := (C.skew_entries p _).1
  have hh (m l : Fin 3) : C.A m.succ p l.succ 0 = -C.k m l p :=
    (C.spatial_boost m l p).2.1
  rw [comm,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,
    Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun l => C.A j.succ p k.succ l * C.A i.succ p l 0)]
  simp only [he,mul_zero,zero_add,hh,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add]
  rfl

private theorem bracket_boost (p : M) (i j k : Fin 3) :
    (∑ l, C.structureCoeff i.succ j.succ l p • C.A l p) k.succ 0 =
      -(∑ l, C.r i p l j * C.k l k p) + ∑ l, C.r j p l i * C.k l k p := by
  rw [Fin.sum_univ_succ,(C.spatial_structure i j p).1,zero_smul,zero_add,Matrix.sum_apply]
  have hh (l : Fin 3) : C.A l.succ p k.succ 0 = -C.k l k p := (C.spatial_boost l k p).2.1
  simp only [Matrix.smul_apply,smul_eq_mul,hh,(C.spatial_structure i j p).2,
    sub_mul,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  ring

private theorem mixed_entry (p : M) (i j : Fin 3) :
    C.F i.succ j.succ p i.succ 0 =
      -D I (C.e i.succ) (C.k i j) p + D I (C.e j.succ) (C.k i i) p +
      (∑ l, C.r i p l j * C.k i l p) - (∑ l, C.r j p l i * C.k l i p) +
      (∑ l, C.r i p l i * C.k l j p) + ∑ l, C.r j p i l * C.k i l p := by
  have h (m : Fin 3) : (fun q => C.A m.succ q i.succ 0) = fun q => -C.k i m q := by
    funext q
    rw [(C.spatial_boost m i q).2.1,C.k_symm]
  have h₁ : ∑ l, C.r i p l j * C.k l i p = ∑ l, C.r i p l j * C.k i l p :=
    Finset.sum_congr rfl fun l _ => by rw [C.k_symm l i]
  have h₂ : ∑ l, C.r i p i l * C.k j l p = -(∑ l, C.r i p l i * C.k l j p) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    have ht : C.r i p i l = -C.r i p l i := (C.skew_entries p (C.e i.succ p)).2.1 i l
    rw [ht,neg_mul,C.k_symm j l]
  rw [C.cartan_frame,Matrix.add_apply,Matrix.sub_apply,Matrix.sub_apply,C.comm_boost,
    C.bracket_boost,h₁,h₂]
  simp only [matrix,Matrix.of_apply,h,D,mvfderiv_fun_neg,neg_apply]
  ring

theorem momentum_ricci (p : M) (j : Fin 3) :
    C.momentumEntry j p = -C.metric.ricciValue p (C.e j.succ p) (C.e 0 p) := by
  have ht : ∑ i, D I (C.e j.succ) (C.k i i) p = 0 := C.trace_derivative p _
  have hs : ∑ i, ∑ l, C.r j p l i * C.k l i p =
      ∑ i, ∑ l, C.r j p i l * C.k i l p := Finset.sum_comm
  rw [momentumEntry,C.beta_trace,C.ricci_trace_F,Fin.sum_univ_succ (f := fun i : Fin 4 => C.F i j.succ p i 0),C.temporal_diagonal_F,zero_add]
  simp only [C.mixed_entry,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,ht,hs]
  ring

theorem vacuum_momentum (hv : C.metric.Vacuum) : C.Momentum := by
  apply C.momentum_iff.mpr
  intro p j
  rw [C.momentum_ricci,SmoothMetric.ricciValue,hv]
  simp

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

theorem vacuum_divK (hv : C.metric.Vacuum) (p : N) (l : Fin 3) :
    C.divK L p (C.leafE J j l p) = 0 :=
  C.momentum_leaf L (C.vacuum_momentum hv) p l

end Curvature.Connection.Setting
