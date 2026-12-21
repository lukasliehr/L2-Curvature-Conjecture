import Curvature.ScalarRegion.Energy.Slices

/-!
# Mixed and bulk estimates for continuous square sums

Lemma 124.7 (`st:fm187-1:cut-energy`). The time L¹ norm of the
source is obtained from the integrable unweighted square integral.
To compare space-time L² with the supremum, both the lapse and the
clock width are bounded by one.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.CutData
open Bel Energy

structure Square (R : CutData) (f : ChartPoint → ℝ) : Prop where
  cont : ContinuousOn f R.Ω
  pos : ∀ p ∈ R.Ω, 0 ≤ f p

def L1L2 (R : CutData) (f : ChartPoint → ℝ) :=
  eLpNorm (fun s => (R.sliceSize f s).toReal) 1 (volume.restrict R.J)

namespace Square

variable {R : CutData} {f g : ChartPoint → ℝ} (hf : R.Square f)
include hf

theorem slice (s : ℝ) :
    R.sliceSize f s < ⊤ ∧ (R.sliceSize f s).toReal ^ 2 = R.sliceIntegral f s :=
  root_eq (R.slice_mem hf.cont s) ((R.ae_slice s).mono fun _ hx => hf.pos _ hx)

theorem slice_root (s : ℝ) : (R.sliceSize f s).toReal = Real.sqrt (R.sliceIntegral f s) := by
  rw [← (hf.slice s).2,Real.sqrt_sq ENNReal.toReal_nonneg]

theorem bulk :
    rootSize R.bulkMeasure f < ⊤ ∧ (rootSize R.bulkMeasure f).toReal ^ 2 = ∫ p in R.Ω, f p ∂R.dV :=
  root_eq (R.bulk_mem hf.cont) (R.ae_bulk.mono hf.pos)

theorem time_mem : IntegrableOn (fun s => (R.sliceSize f s).toReal) R.J := by
  have hh := (R.slices hf.cont).1.integrableOn (s := R.J)
  have he : ∀ᵐ s ∂volume.restrict R.J, 0 ≤ R.sliceIntegral f s :=
    .of_forall fun s => by rw [← (hf.slice s).2]; exact sq_nonneg _
  have h := mem_root hh he
  simp_rw [hf.slice_root]
  exact h.integrable (by norm_num)

theorem time_size :
    R.L1L2 f < ⊤ ∧ (R.L1L2 f).toReal = ∫ s in R.J, (R.sliceSize f s).toReal := by
  have hi : Integrable (fun s => (R.sliceSize f s).toReal) (volume.restrict R.J) := hf.time_mem
  refine ⟨(memLp_one_iff_integrable.mpr hi).eLpNorm_lt_top,?_⟩
  rw [L1L2,eLpNorm_one_eq_lintegral_enorm,← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
  simp only [Real.norm_of_nonneg ENNReal.toReal_nonneg]

theorem bulk_le_sup (F : Frame R) (hs : R.supSize f < ⊤) :
    (∫ p, f p ∂R.bulkMeasure) ≤ (R.supSize f).toReal ^ 2 := by
  let B := (R.supSize f).toReal ^ 2
  have hb : ∀ s ∈ R.J, R.sliceIntegral f s ≤ B := by
    intro s h
    rw [← (hf.slice s).2]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hs.ne (le_iSup (fun u : R.J => R.sliceSize f u.val) ⟨s,h⟩)) _
  refine (R.bulk_le F hf.cont hf.pos).trans
    ((setIntegral_mono_on (R.slices hf.cont).1.integrableOn
      (integrableOn_const (isCompact_Icc.measure_ne_top)) measurableSet_Icc hb).trans ?_)
  rw [setIntegral_const,Real.volume_real_Icc_of_le R.width.le,smul_eq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) F.width_le

theorem bulk_root_le (F : Frame R) (hs : R.supSize f < ⊤) :
    (rootSize R.bulkMeasure f).toReal ≤ (R.supSize f).toReal :=
  le_of_sq_le_sq (hf.bulk.2.trans_le (hf.bulk_le_sup F hs)) ENNReal.toReal_nonneg

theorem product_bulk (F : Frame R) (hs : R.supSize g < ⊤) (hg : R.Square g) :
    (∫ p, Real.sqrt (f p) * Real.sqrt (g p) ∂R.bulkMeasure) ≤
      (rootSize R.bulkMeasure f).toReal * (R.supSize g).toReal :=
  (root_product (R.bulk_mem hf.cont) (R.ae_bulk.mono hf.pos)
    (R.bulk_mem hg.cont) (R.ae_bulk.mono hg.pos)).2.trans
      (mul_le_mul_of_nonneg_left (hg.bulk_root_le F hs) ENNReal.toReal_nonneg)

theorem product_slices (F : Frame R) (hs : R.supSize g < ⊤) (hg : R.Square g) :
    (∫ p, Real.sqrt (f p) * Real.sqrt (g p) ∂R.bulkMeasure) ≤
      (R.L1L2 f).toReal * (R.supSize g).toReal := by
  let w := fun p => Real.sqrt (f p) * Real.sqrt (g p)
  have hw : ContinuousOn w R.Ω := hf.cont.sqrt.mul hg.cont.sqrt
  refine (R.bulk_le F hw (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans ?_
  rw [hf.time_size.2,← integral_mul_const]
  refine setIntegral_mono_on (R.slices hw).1.integrableOn
    (hf.time_mem.mul_const _) measurableSet_Icc (fun s h => ?_)
  exact (root_product (R.slice_mem hf.cont s) ((R.ae_slice s).mono fun _ hx => hf.pos _ hx)
    (R.slice_mem hg.cont s) ((R.ae_slice s).mono fun _ hx => hg.pos _ hx)).2.trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hs.ne
        (le_iSup (fun u : R.J => R.sliceSize g u.val) ⟨s,h⟩)) ENNReal.toReal_nonneg)

end Square
end Curvature.ScalarRegion.CutData
