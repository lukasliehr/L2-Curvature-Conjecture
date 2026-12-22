import Curvature.Connection.KEvolution.Hessian
import Curvature.Connection.KEvolution.Norm

/-!
# Projected evolution of the signed second form

Lemma 37.28 (`st:connection:k-evolution`). Use the mixed entry
with output i and input zero in the curvature of the ordered pair
(j,0). The bracket and the commutator each supply a rotation of
one slot of k. The lapse Hessian is initially in the order (j,i).
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem electric_F (i j : Fin 3) (p : M) :
    C.electric i j p = C.F j.succ 0 p i.succ 0 := by
  rw [electric,F,C.Fform_entry,sign_succ,one_mul,C.metric.lower_mixed,C.metric.symm]

private theorem evolution_comm (i j : Fin 3) (p : M) :
    comm (C.A j.succ p) (C.A 0 p) i.succ 0 =
      -(∑ l, C.r j p l i * C.a l p) - ∑ l, C.q p l i * C.k l j p := by
  have hz (μ : Fin 4) : C.A μ p 0 0 = 0 := (C.skew_entries p _).1
  have h₁ (l : Fin 3) : C.A j.succ p i.succ l.succ * C.A 0 p l.succ 0 =
      -(C.r j p l i * C.a l p) := by
    have hr : C.A j.succ p i.succ l.succ = -C.r j p l i :=
      (C.skew_entries p (C.e j.succ p)).2.1 i l
    rw [hr,(C.temporal_boost l p).2.1,neg_mul]
  have h₂ (l : Fin 3) : C.A 0 p i.succ l.succ * C.A j.succ p l.succ 0 =
      C.q p l i * C.k l j p := by
    have hq : C.A 0 p i.succ l.succ = -C.q p l i := C.q_skew p i l
    rw [hq,(C.spatial_boost j l p).2.1,neg_mul_neg,C.k_symm j l]
  rw [comm,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_succ,
    Fin.sum_univ_succ (f := fun l => C.A 0 p i.succ l * C.A j.succ p l 0)]
  simp only [hz,mul_zero,zero_add,h₁,h₂,Finset.sum_neg_distrib]

private theorem evolution_bracket (i j : Fin 3) (p : M) :
    (∑ l, C.structureCoeff j.succ 0 l p • C.A l p) i.succ 0 =
      -(C.a j p * C.a i p) + (C.kSq i j p + ∑ l, C.q p l j * C.k i l p) := by
  have hs (l : Fin 4) : C.structureCoeff j.succ 0 l p = -C.structureCoeff 0 j.succ l p := by
    rw [C.structure_eq,C.structure_eq,neg_sub]
  have he (l : Fin 3) : C.structureCoeff j.succ 0 l.succ p * C.A l.succ p i.succ 0 =
      C.k i l p * C.k l j p + C.q p l j * C.k i l p := by
    rw [hs,(C.temporal_structure j p).2,(C.spatial_boost l i p).2.1,neg_mul_neg,
      C.k_symm l i,R,C.k_symm j l]
    ring
  rw [Matrix.sum_apply,Fin.sum_univ_succ]
  simp only [Matrix.smul_apply,smul_eq_mul,he,Finset.sum_add_distrib]
  rw [hs,(C.temporal_structure j p).1,(C.temporal_boost i p).2.1,neg_mul]
  rfl

theorem electric_expansion (i j : Fin 3) (p : M) :
    C.electric i j p = C.nablaA j i p + C.a j p * C.a i p +
      C.nablaTk i j p - C.kSq i j p := by
  have ha : (fun x => C.A 0 x i.succ 0) = C.a i := funext fun x => (C.temporal_boost i x).2.1
  have hk : (fun x => C.A j.succ x i.succ 0) = fun x => -C.k i j x := by
    funext x
    rw [(C.spatial_boost j i x).2.1,C.k_symm j i]
  rw [C.electric_F,C.cartan_frame,Matrix.add_apply,Matrix.sub_apply,Matrix.sub_apply,
    C.evolution_comm,C.evolution_bracket]
  simp only [matrix,Matrix.of_apply,ha,hk,nablaA,nablaTk,d,T,D,mvfderiv_fun_neg,neg_apply]
  ring

/-- The projected derivative is the one with both moving slots
corrected. No vacuum equation is needed. -/
theorem k_evolution (i j : Fin 3) (p : M) :
    C.nablaTk i j p = C.electric i j p -
      (lapse I g t p)⁻¹ * C.spatialHessian (lapse I g t) i j p + C.kSq i j p := by
  rw [C.electric_expansion,C.spatialHessian_symm C.lapse_smooth i j,C.lapse_hessian,
    inv_mul_cancel_left₀ (lapse_pos (C.timelike p)).ne']
  ring

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {e : N → M}
    (L : Level I J t s e)

/-- Intrinsic version on any smooth parametrization of an attained level. -/
theorem k_evolution_leaf (i j : Fin 3) (p : N) :
    C.nablaTk i j (e p) = C.electric i j (e p) - (lapse I g t (e p))⁻¹ *
      hessian (C.spatial L).toSmoothMetric (lapse I g t ∘ e) p
        (C.leafE J e i p) (C.leafE J e j p) + C.kSq i j (e p) := by
  rw [← C.spatialHessian_eq L C.lapse_smooth,C.k_evolution]

end Curvature.Connection.Setting
