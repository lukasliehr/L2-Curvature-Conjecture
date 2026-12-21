import Curvature.Analysis.CalderonZygmund.Strong.Core

/-!
# Extending the multiplier from the intersection with L²

For Theorem 11.20(i) (`sc:cz:Lp`), bound the linear map on the
submodule with its inherited Lᵖ norm and extend with the same operator
norm. The agreement condition uses particular representatives only
up to equality almost everywhere.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Elliptic.CZ.Strong

def Estimate (T : L2 →L[ℂ] L2) (p K : ℝ) : Prop :=
  ∀ f : L2, eLpNorm (T f) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume

variable {p K : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {T : L2 →L[ℂ] L2}

namespace Estimate

variable (h : Estimate T p K)

include h in
theorem mem (f : core p) : MemLp (T (asTwo p f)) (ENNReal.ofReal p) volume := by
  refine ⟨(Lp.memLp _).1,(h _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩
  rw [eLpNorm_congr_ae (asTwo_ae f)]
  exact (Lp.memLp _).2

def lift : core p →ₗ[ℂ] LP p where
  toFun f := (h.mem f).toLp _
  map_add' f g := by
    apply Lp.ext
    apply (h.mem (f+g)).coeFn_toLp.trans
    rw [map_add,map_add]
    exact (Lp.coeFn_add _ _).trans (((h.mem f).coeFn_toLp.symm.add
      (h.mem g).coeFn_toLp.symm).trans (Lp.coeFn_add _ _).symm)
  map_smul' c f := by
    apply Lp.ext
    apply (h.mem (c • f)).coeFn_toLp.trans
    rw [map_smul,map_smul]
    exact (Lp.coeFn_smul c _).trans (((h.mem f).coeFn_toLp.symm.const_smul c).trans
      (Lp.coeFn_smul c _).symm)

theorem lift_ae (f : core p) : ⇑(h.lift f) =ᵐ[volume] T (asTwo p f) :=
  (h.mem f).coeFn_toLp

theorem lift_bound (hK : 0 ≤ K) (f : core p) : ‖h.lift f‖ ≤ K * ‖f‖ := by
  have he := h (asTwo p f)
  rw [eLpNorm_congr_ae (asTwo_ae f),← eLpNorm_congr_ae (h.lift_ae f),← Lp.enorm_def,
    ← Lp.enorm_def,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hK] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (norm_nonneg _))).mp he

include h in
theorem extend (hK : 0 ≤ K) :
    ∃ U : LP p →L[ℂ] LP p, Agrees T U ∧ ‖U‖ ≤ K ∧
      ∀ V : LP p →L[ℂ] LP p, Agrees T V → V = U := by
  let L := h.lift.mkContinuous K (h.lift_bound hK)
  obtain ⟨U,hu,hN,hU⟩ := Sobolev.extension_of_dense_submodule (core p) (dense p) L
  refine ⟨U,?_,hN.trans_le (L.opNorm_le_bound hK (h.lift_bound hK)),fun V hv => hU V ?_⟩
  · intro f g he
    let x : core p := ⟨f,(Lp.memLp g).ae_eq he.symm⟩
    have hh : asTwo p x = g := Lp.ext ((asTwo_ae x).trans he)
    rw [← hh]
    exact ((hu x) ▸ h.lift_ae x)
  · intro x
    exact Lp.ext ((hv x.val _ (asTwo_ae x).symm).trans (h.lift_ae x).symm)

end Estimate
end Curvature.Elliptic.CZ.Strong
