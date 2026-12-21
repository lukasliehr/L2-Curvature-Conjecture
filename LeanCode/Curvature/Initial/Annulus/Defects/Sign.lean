import Curvature.Initial.Annulus.InputBounds

/-!
# Sign reversal on the same input neighbourhood

Theorem 46.6 (`st:initial-defects:normalized-data:theorem`), part (1).
The sign change preserves the full chart constraints. Then use
the same extension branch twice to identify both representatives
pointwise, before dilating or projecting.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus

open Extension.Classical (X Sym Choices Setup Matrix3 matrixField metricTrace normKsq
  matrixField_neg normKsq_neg_at divergence_neg_at project_neg)
open Extension.Radial (partial₁)
open RicciCoordinates (field axis)

namespace Input

variable (d : Input)

theorem neg_patch : Einstein.ConstraintFields.Patch d.domain (matrixField d.g) (matrixField (-d.k)) :=
  ⟨d.domain.isOpen,d.patch.metric,
    fun i j => (Extension.Classical.entry i j).contDiff.comp_contDiffOn d.second.neg,
    d.positive,fun x _ => (Extension.Classical.mem_Sym _).mp ((-d.k) x).property⟩

def reversed : Input where
  domain := d.domain
  contains := d.contains
  g := d.g
  k := -d.k
  metric := d.metric
  second := d.second.neg
  positive := d.positive
  maximal x hx := by
    have ht := (contractions d.patch hx).1.symm.trans (d.maximal x hx)
    rw [(contractions d.neg_patch hx).1,matrixField_neg]
    simp only [metricTrace,Pi.neg_apply,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr ht
  momentum x hx j := by
    have hd (i q l : Fin 3) : partial₁ i (fun y => (-matrixField d.k) y q l) x =
        -partial₁ i (fun y => matrixField d.k y q l) x := by
      simp only [partial₁,Pi.neg_apply,Matrix.neg_apply,fderiv_fun_neg,neg_apply]
    rw [div d.neg_patch hx,matrixField_neg,divergence_neg_at (k := matrixField d.k) _ rfl hd,
      PiLp.neg_apply,← div d.patch hx,d.momentum x hx,neg_zero]
  hamiltonian x hx := by
    rw [d.hamiltonian x hx,(contractions d.patch hx).2,(contractions d.neg_patch hx).2,
      matrixField_neg,normKsq_neg_at (k := matrixField d.k) (k' := -matrixField d.k) _ rfl]

theorem data_reversed : d.reversed.data = d.data.reversed := rfl

theorem eta_reversed : d.reversed.η = d.η := by
  rw [eta_eq,data_reversed,Extension.Classical.Data.δ_reversed,← eta_eq]

end Input

namespace CutoffInput

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

def reversed : CutoffInput p := ⟨D.d.reversed,by rw [D.d.eta_reversed]; exact D.small⟩

theorem joined_sign :
    D.reversed.g₀ = D.g₀ ∧ D.reversed.k₀ = -D.k₀ := by
  have he := S.low D.d.data (D.d.eta_eq.symm.trans_le
    (D.strict.le.trans (ENNReal.ofReal_le_ofReal p.W.threshold.2)))
  obtain ⟨hg,hk⟩ := D.w.reversed D.reversed.w S.estimates S.branch he.1
  exact ⟨congrArg matrixField hg,(congrArg matrixField hk).trans (matrixField_neg _)⟩

theorem sign :
    D.reversed.h = D.h ∧ D.reversed.g = D.g ∧ D.reversed.l = -D.l ∧ D.reversed.k = -D.k := by
  have hh : D.reversed.h = D.h := by unfold h; rw [D.joined_sign.1]
  have hg : D.reversed.g = D.g := by unfold g; rw [hh]
  have hl : D.reversed.l = -D.l := by
    funext x
    rw [l,D.joined_sign.2,Pi.neg_apply,smul_neg]
    rfl
  refine ⟨hh,hg,hl,?_⟩
  funext x
  rw [k,hg,hl,Pi.neg_apply,smul_neg,project_neg]
  rfl

end CutoffInput
end Curvature.Initial.Annulus
