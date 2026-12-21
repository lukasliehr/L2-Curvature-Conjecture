import Curvature.Registration.BoostDerivatives.Clocks
import Curvature.Registration.TiltedK.Regular.Field

/-!
# The observer norm of the second form

For `st:fd034-2:boost-derivatives`, the ambient zero extension and the
restriction to the clock kernel give exactly the same ordered sum.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Boost

open DivCurl Observer

section Basis

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} {T : V}

theorem Frame.adapted (b : Frame g T) (hd : finrank ℝ V = 4) :
    ∃ c : Basis (Fin 4) ℝ V, c 0 = T ∧ (∀ i, c i.succ = b.e i) ∧ LorentzFrame g c 0 := by
  let e : Fin 4 → V := Fin.cons T b.e
  have he (i j) : g (e i) (e j) = if i = j then (if i = 0 then -1 else 1) else 0 := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact b.unit
    · rename_i j
      rw [b.symm]
      simp [e,b.normal,Ne.symm (Fin.succ_ne_zero j)]
    · simp [e,b.normal]
    · simp [e,b.ortho]
  have hi : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have h := congrArg (g (e i)) ha
    simp only [map_sum,map_smul,smul_eq_mul,he,mul_ite,mul_zero,
      Fintype.sum_ite_eq,map_zero] at h
    split_ifs at h <;> simpa using h
  let c := basisOfLinearIndependentOfCardEqFinrank hi (by rw [Fintype.card_fin,hd])
  have hc (i) : c i = e i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  exact ⟨c,hc 0,fun i => hc i.succ,fun i j => by rw [hc,hc,he]⟩

end Basis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {t : M → ℝ}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {p : M}

theorem observer_second (hg : IsLorentzian I g) (hd : finrank ℝ E = 4)
    (ht : clockSquare I g t p < 0) (b : ClockFrame I g t p) :
    hg.observerNorm (normal_unit ht) (extendedSecondField I hg t p) =
      blockNorm (b.second (hg.vectorDerivative (normal I g t) p).toLinearMap) := by
  obtain ⟨c,hc,he,hb⟩ := b.adapted ((tangent_finrank (I := I) p).trans hd)
  change Real.sqrt (hg.observerSquared (normal_unit ht) (extendedSecondField I hg t p)) = _
  rw [hg.observerSquared_ortho (normal_unit ht) hb hc,
    blockNorm]
  apply congrArg Real.sqrt
  let K := extendedSecond I hg t p
  have heval (j : Fin 2 → Fin 4) :
      Tensor.components c 0 2 (extendedSecondField I hg t p) (Fin.elim0,j) =
        K (c (j 0)) (c (j 1)) := by
    rw [Tensor.components_eq_evaluate,extendedSecondField_value]
    rfl
  rw [Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,
    ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp,Fintype.sum_prod_type]
  change (∑ i, ∑ j, Tensor.components c 0 2 (extendedSecondField I hg t p)
    (Fin.elim0,![i,j]) ^ 2) = _
  have hz (v) : K (c 0) v = 0 := hc.symm ▸ (extendedSecond_normal I hg t p ht v).1
  have hz' (v) : K v (c 0) = 0 := hc.symm ▸ (extendedSecond_normal I hg t p ht v).2
  simp only [heval,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [Fin.sum_univ_succ]
  simp only [hz,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ,hz',zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he,he,show K (b.e i) (b.e j) = _ from
    extendedSecond_spatial I hg t p _ _ (b.normal i) (b.normal j)]
  rfl

end Curvature.Registration.Boost
