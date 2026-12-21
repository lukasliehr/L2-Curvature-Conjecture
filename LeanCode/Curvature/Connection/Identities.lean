import Curvature.Connection.Identities.Vacuum
import Curvature.Connection.Identities.Divergence

/-!
# Spatial divergence in Coulomb gauge

Lemma 37.8 (`st:connection:S-lemma`). All linear relations on the
two boost entries are preserved by spatial divergence. Its remaining
entry is the negative of the momentum component and the additional
term from differentiating the free frame index. With zero momentum
only the latter survives.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem S_time (p : M) : C.S p 0 0 = 0 := by
  rw [C.S_entry]
  apply Finset.sum_eq_zero
  intro i _
  have he : (fun q => C.A i.succ q 0 0) = fun _ => 0 :=
    funext fun _ => (C.skew_entries _ _).1
  rw [he,D,mvfderiv_const,zero_apply,(C.skew_entries p _).1,sub_zero]

theorem S_symmetric (p : M) (j : Fin 3) : C.S p 0 j.succ = C.S p j.succ 0 := by
  rw [C.S_entry,C.S_entry]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) ?_ ((C.skew_entries _ _).2.2 _)
  exact congrArg (fun f => D I (C.e i.succ) f p)
    (funext fun _ => (C.skew_entries _ _).2.2 _)

theorem S_boost (p : M) (j : Fin 3) :
    C.S p 0 j.succ =
      -C.momentumEntry j p - ∑ i, ∑ m, C.k i m p * C.r i p m j := by
  have he (i : Fin 3) : (fun q => C.A i.succ q 0 j.succ) = fun q => -C.k i j q :=
    funext fun q => (C.spatial_boost i j q).1
  have hh (i : Fin 3) :
      C.Aform p (C.spatialDerivative p (C.e i.succ p) i) 0 j.succ =
        -∑ l, C.r i p l i * C.k l j p := by
    rw [C.spatialDerivative_eq,map_sum,Matrix.sum_apply,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul,Matrix.smul_apply,smul_eq_mul]
    change C.r i p l i * C.A l.succ p 0 j.succ = _
    rw [(C.spatial_boost l j p).1,mul_neg]
  have hs : ∑ i, ∑ m, C.k i m p * C.r i p m j = ∑ i, ∑ m, C.r i p m j * C.k i m p :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [C.S_entry,momentumEntry,C.beta_trace,hs]
  simp only [he,hh,D,mvfderiv_fun_neg,neg_apply,sub_neg_eq_add,Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

theorem S_entries (hc : C.Coulomb) (hm : C.Momentum) (p : M) :
    C.S p 0 0 = 0 ∧
    (∀ j : Fin 3, C.S p 0 j.succ = C.S p j.succ 0 ∧
      C.S p 0 j.succ = -(∑ i, ∑ m, C.k i m p * C.r i p m j)) ∧
    ∀ i j : Fin 3, C.S p i.succ j.succ = 0 := by
  refine ⟨C.S_time p,fun j => ⟨C.S_symmetric p j,?_⟩,
    fun i j => congrArg (fun A : Rotation => A i j) (hc p)⟩
  rw [C.S_boost,C.momentum_iff.mp hm,neg_zero,zero_sub]

theorem S_products (hc : C.Coulomb) (hm : C.Momentum) (p : M) (j : Fin 3) :
    C.S p 0 j.succ = ∑ i : Fin 3, ∑ m : Fin 3, C.A i.succ p m.succ 0 * C.A i.succ p m.succ j.succ := by
  rw [((C.S_entries hc hm p).2.1 j).2,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [(C.spatial_boost i m p).2.1,neg_mul]; rfl

end Curvature.Connection.Setting
