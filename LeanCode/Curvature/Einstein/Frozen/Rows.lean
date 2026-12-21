import Curvature.Einstein.Frozen.State

/-!
# The scalar equation and all five first-order rows

For `st:einstein-a:frozen-system` the pointwise calculation only
needs the agreement of the two mixed derivatives with one time index.
No regularity of the coefficients or of the jets enters this identity.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Frozen
open Wave (Eucl)

variable {q : ℕ} {z : Mat 4}

def jet (u : Eucl q) (p : Fin 4 → Eucl q) : State q :=
  pack u (p 0) (fun j => p j.succ)

def contraction (z : Mat 4) (D : Fin 4 → Fin 4 → Eucl q) : Eucl q :=
  ∑ α, ∑ β, z⁻¹ α β • D α β

def firstOrder (z : Mat 4) (U : State q) (dU : Fin 4 → State q) : State q :=
  A₀ q z (dU 0) + (∑ j, A q z j (dU j.succ)) + B q U

theorem rows (hz : z.IsSymm) (u v : Eucl q) (w : Fin 3 → Eucl q)
    (du dv : Fin 4 → Eucl q) (dw : Fin 4 → Fin 3 → Eucl q) :
    firstOrder z (pack u v w) (fun α => pack (du α) (dv α) (dw α)) =
      pack (du 0 - v)
        ((-(z⁻¹ 0 0)) • dv 0 - ∑ j : Fin 3,
          ((2 * row z⁻¹ j) • dv j.succ + ∑ k, spatial z⁻¹ j k • dw j.succ k))
        (fun k => (∑ j, spatial z⁻¹ k j • dw 0 j) -
          ∑ j : Fin 3, spatial z⁻¹ k j • dv j.succ) := by
  simp only [firstOrder,A₀_pack,A_pack,B_pack]
  rw [pack_sum,pack_add,pack_add]
  simp only [Finset.sum_const_zero,add_zero,pack_eq_iff,sub_eq_add_neg,matAct,neg_mul,
    neg_smul,← Finset.sum_neg_distrib,neg_add]
  refine ⟨trivial,trivial,?_⟩
  · funext k
    simp only [Pi.add_apply]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [(spatial_symm hz.inv).apply k j]

theorem rows_iff (hz : z.IsSymm) (u v : Eucl q) (w : Fin 3 → Eucl q)
    (du dv : Fin 4 → Eucl q) (dw : Fin 4 → Fin 3 → Eucl q) (F : Eucl q) :
    firstOrder z (pack u v w) (fun α => pack (du α) (dv α) (dw α)) = source F ↔
      du 0 - v = 0 ∧
        (-(z⁻¹ 0 0)) • dv 0 - (∑ j : Fin 3,
          ((2 * row z⁻¹ j) • dv j.succ + ∑ k, spatial z⁻¹ j k • dw j.succ k)) = -F ∧
        ∀ k, (∑ j, spatial z⁻¹ k j • dw 0 j) -
          (∑ j : Fin 3, spatial z⁻¹ k j • dv j.succ) = 0 := by
  rw [rows hz,source,pack_eq_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => funext_iff

theorem contraction_split (hz : z.IsSymm) (D : Fin 4 → Fin 4 → Eucl q)
    (hm : ∀ j : Fin 3, D 0 j.succ = D j.succ 0) :
    contraction z D = z⁻¹ 0 0 • D 0 0 + ∑ j : Fin 3,
      ((2 * row z⁻¹ j) • D j.succ 0 + ∑ k, spatial z⁻¹ j k • D j.succ k.succ) := by
  rw [contraction,Fin.sum_univ_succ,Fin.sum_univ_succ,add_assoc,← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Fin.sum_univ_succ,← add_assoc,hm j,hz.inv.apply 0 j.succ,← add_smul,← two_mul]
  rfl

theorem reduction (hz : z.IsSymm) (u : Eucl q) (p : Fin 4 → Eucl q)
    (D : Fin 4 → Fin 4 → Eucl q) (hm : ∀ j : Fin 3, D 0 j.succ = D j.succ 0) :
    firstOrder z (jet u p) (fun α => jet (p α) (D α)) = source (contraction z D) := by
  apply (rows_iff hz u (p 0) (fun j => p j.succ) p (fun α => D α 0)
    (fun α j => D α j.succ) _).mpr
  refine ⟨sub_self _,?_,fun k => ?_⟩
  · rw [contraction_split hz D hm,neg_smul,neg_add,sub_eq_add_neg]
  · simp only [hm,sub_self]

theorem reduction_iff (hz : z.IsSymm) (u : Eucl q) (p : Fin 4 → Eucl q)
    (D : Fin 4 → Fin 4 → Eucl q) (hm : ∀ j : Fin 3, D 0 j.succ = D j.succ 0)
    (F : Eucl q) :
    firstOrder z (jet u p) (fun α => jet (p α) (D α)) = source F ↔ contraction z D = F := by
  rw [reduction hz u p D hm,source,source,pack_eq_iff]
  simp

end Curvature.Einstein.Frozen
