import Curvature.Analysis.CalderonZygmund.Interpolation.Truncate
import Curvature.Sobolev.Operators
import Curvature.Elliptic.CZBackground.Measure

/-!
# The dense common subspace of L² and Lᵖ

For `sc:cz:Lp`, use bounded compact truncations of the same
representative for any pair of exponents. The target classes agree
almost everywhere by uniqueness of the limit in measure.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Elliptic.CZ

abbrev LP (p : ℝ) := Lp ℂ (ENNReal.ofReal p) (volume : Measure X)

theorem fact_one {p : ℝ} (hp : 1 < p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.mpr hp.le⟩

namespace Strong

variable {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

def core (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] : Submodule ℂ (LP p) where
  carrier := {f | MemLp f 2 volume}
  zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm
  add_mem' {f g} hf hg := (MemLp.add hf hg).ae_eq (Lp.coeFn_add f g).symm
  smul_mem' c f hf := (MemLp.const_smul hf c).ae_eq (Lp.coeFn_smul c f).symm

theorem mem_core (f : core p) : MemLp f.val 2 volume := f.property

def asTwo (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] : core p →ₗ[ℂ] L2 where
  toFun f := (mem_core f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (mem_core (f+g)).coeFn_toLp.trans ((Lp.coeFn_add f.val g.val).trans ?_)
    exact ((mem_core f).coeFn_toLp.symm.add (mem_core g).coeFn_toLp.symm).trans
      (Lp.coeFn_add _ _).symm
  map_smul' c f := by
    apply Lp.ext
    refine (mem_core (c • f)).coeFn_toLp.trans ((Lp.coeFn_smul c f.val).trans ?_)
    exact ((mem_core f).coeFn_toLp.symm.const_smul c).trans (Lp.coeFn_smul c _).symm

theorem asTwo_ae (f : core p) : ⇑(asTwo p f) =ᵐ[volume] f.val := (mem_core f).coeFn_toLp

def approx (f : LP p) (n : ℕ) : LP p :=
  (truncate_memLp (Lp.stronglyMeasurable f).measurable n _).toLp _

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem approx_ae (f : LP p) (n : ℕ) :
    ⇑(approx f n) =ᵐ[volume] truncate f n :=
  (truncate_memLp (Lp.stronglyMeasurable f).measurable n _).coeFn_toLp

theorem approx_mem (f : LP p) (n : ℕ) : approx f n ∈ core p :=
  (truncate_memLp (Lp.stronglyMeasurable f).measurable n 2).ae_eq (approx_ae f n).symm

theorem approx_tendsto (f : LP p) : Tendsto (approx f) atTop (𝓝 f) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine (truncate_tendsto Fact.out ENNReal.ofReal_ne_top (Lp.memLp f)).congr ?_
  intro n
  exact eLpNorm_congr_ae ((approx_ae f n).symm.sub (.refl _ _))

theorem dense (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Dense (core p : Set (LP p)) :=
  fun f => mem_closure_of_tendsto (approx_tendsto f) (.of_forall (approx_mem f))

def Agrees (T : L2 →L[ℂ] L2) (U : LP p →L[ℂ] LP p) :=
  ∀ (f : LP p) (g : L2), ⇑f =ᵐ[volume] g → ⇑(U f) =ᵐ[volume] T g

theorem agreement {T : L2 →L[ℂ] L2} {U : LP p →L[ℂ] LP p} {V : LP q →L[ℂ] LP q}
    (hu : Agrees T U) (hv : Agrees T V) {f : LP p} {g : LP q} (he : ⇑f =ᵐ[volume] g) :
    ⇑(U f) =ᵐ[volume] V g := by
  have ha := tendstoInMeasure_of_tendsto_Lp (U.continuous.continuousAt.tendsto.comp
    (approx_tendsto f))
  have hb := tendstoInMeasure_of_tendsto_Lp (V.continuous.continuousAt.tendsto.comp
    (approx_tendsto g))
  refine in_measure_unique ha (hb.congr (fun n => ?_) (.refl _ _))
  let h := truncate_memLp (Lp.stronglyMeasurable f).measurable n 2
  exact (hv _ (h.toLp _) ((approx_ae g n).trans ((truncate_congr he n).symm.trans
    h.coeFn_toLp.symm))).trans (hu _ _ ((approx_ae f n).trans h.coeFn_toLp.symm)).symm

end Strong
end Curvature.Elliptic.CZ
