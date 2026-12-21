import Curvature.Registration.Prefix.JetEnergy.Mixed

/-!
# Temporal connection terms on the actual member

For Step 3 of `jet:energy`, restrict both temporal mixed norms,
retaining their original outer time measure. The derivative exponent
drops from 42/13 to three at a cost of the volume to the power 1/42.
All three factors of the quadratic terms are measured in L⁶.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Prefix.Jets (volumeFactor sliceFactor)
open Regional.Background (scalar_holder triples)
open ScalarRegion (partialLength)
open Connection (Mat)
local notation "b₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)

namespace UnitSlab

variable (R : UnitSlab true)

theorem temporal_smooth : R.MatrixSmooth R.A₀ := fun _ j k => R.C.smooth_A 0 j k

theorem single_length (U : Unit → R.M → Mat) (p : R.M) :
    R.arrayLength U p = ‖U () p‖ := by
  rw [arrayLength,Fintype.sum_subsingleton _ (),← frobenius_norm_sq,Real.sqrt_sq (norm_nonneg _)]

end UnitSlab

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀}

namespace Family.Base

variable {A : SignedReference s cStar Cext M η} (I : Base W F A)
    {ι : Type*} [Fintype ι] (U : ι → I.cap.R.M → Mat)

attribute [local instance] leafCountable

theorem slice_matrix (p : ℝ≥0∞) (t : I.cap.R.J) :
    I.sliceLp p (I.cap.R.arrayLength U) t.val ≤
      (Cartan.Mixed.Size.lp p).eval (I.cap.R.cartan.slab.slice b₃ t.val)
        (fun x => (I.cap.R.arrayLength U x).toNNReal) := by
  let R := I.cap.R
  have hm : MeasurableEmbedding (R.j t) := MeasurableEmbedding.subtype_coe
    (measurableSet_eq_fun R.slab.clock_smooth.continuous.measurable
      (measurable_const (a := t.val)))
  have he (x : R.M) : ((R.arrayLength U x).toNNReal : ℝ) = R.arrayLength U x :=
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  rw [Cartan.Mixed.Size.eval,R.cartan.slab.slice_eq b₃ t]
  change _ ≤ eLpNorm (fun x => ((R.arrayLength U x).toNNReal : ℝ)) p ((R.μ t).map (R.j t))
  simp_rw [he]
  rw [hm.eLpNorm_map_measure]
  exact (I.slice_eLpNorm t (R.arrayLength U) p).symm.trans_le
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem mixed_matrix (p : ℝ≥0∞) :
    I.mixedLp p (I.cap.R.arrayLength U) ≤ I.cap.R.arrayMixed U 2 (.lp p) := by
  unfold mixedLp UnitSlab.arrayMixed
  refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ I.time_sub)) ?_
  apply eLpNorm_mono_enorm_ae
  filter_upwards [ae_restrict_mem I.cap.R.J.connected.measurableSet] with t ht
  rw [enorm_eq_self,enorm_eq_self]
  exact I.slice_matrix U p ⟨t,ht⟩

theorem temporal_mixed : I.mixedLp ⊤ (I.cap.R.arrayLength I.cap.R.A₀) ≤ 1 :=
  (I.mixed_matrix _ _).trans ((le_self_add.trans I.fields.mixed).trans
    (ENNReal.ofReal_le_one.mpr I.size.2))

theorem differentiated_mixed :
    I.mixedLp 3 (I.cap.R.arrayLength (I.cap.R.dt I.cap.R.A₀)) ≤ volumeFactor F (1/42) := by
  let R := I.cap.R
  have hh : I.mixedLp (42/13) (R.arrayLength (R.dt R.A₀)) ≤ 1 :=
    (I.mixed_matrix _ _).trans ((le_add_self.trans I.fields.mixed).trans
      (ENNReal.ofReal_le_one.mpr I.size.2))
  refine le_trans (I.mixed_domination (g := R.arrayLength (R.dt R.A₀)) (q := 42/13)
    (Prefix.Jets.volumeFactor_lt_top F (by norm_num : (0:ℝ) ≤ 1/42)) ?_)
    (mul_le_of_le_one_right' hh)
  intro t ht
  have he : (3:ℝ≥0∞) ≤ 42/13 := (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr
    (by norm_num)
  rw [mul_comm]
  simpa only [ENNReal.toReal_div,ENNReal.toReal_ofNat,
    show (1:ℝ)/3 - 1/(42/13) = 1/42 by norm_num] using
    I.slice_lower R.temporal_smooth.temporal.cont ht he

theorem time_product (q : ℕ) (hy : I.Y (q+1) < ⊤) :
    I.Mixed (fun p => I.cap.R.arrayLength I.cap.R.A₀ p *
      partialLength I.cap.R.C (I.cap.R.w q) p) (I.Y (q+1)) :=
  (Mixed.product I.cap.R.temporal_smooth.cont (I.cap.R.partial_continuous q) hy
    (fun _ ht => I.partial_size q ht) I.temporal_mixed).mono (mul_one _).le

theorem differentiated_product (q : ℕ) {B : ℝ≥0∞} (hb : B < ⊤)
    (hz : ∀ t ∈ I.cut.J, I.sliceLp 6 (Regional.length I.cap.R (I.cap.R.W q)) t ≤ B) :
    I.Mixed (fun p => I.cap.R.arrayLength (I.cap.R.dt I.cap.R.A₀) p *
      Regional.length I.cap.R (I.cap.R.W q) p) (B * volumeFactor F (1/42)) := by
  letI := (triples 2).2.1
  exact Mixed.product I.cap.R.temporal_smooth.temporal.cont (I.cap.R.length_continuous q)
    hb hz I.differentiated_mixed

theorem quadratic_product (C : I.Configuration) (q : ℕ) {B : ℝ≥0∞}
    (hz : ∀ t ∈ I.cut.J, I.sliceLp 6 (Regional.length I.cap.R (I.cap.R.W q)) t ≤ B) :
    I.Mixed (fun p => (I.cap.R.arrayLength I.cap.R.C.A p *
      I.cap.R.arrayLength I.cap.R.C.A p) * Regional.length I.cap.R (I.cap.R.W q) p) B := by
  letI := (triples 2).1
  letI := (triples 2).2.1
  have ha := I.cap.R.full_smooth.cont
  have he := I.cap.R.length_continuous q
  refine Mixed.uniform ((ha.mul ha).mul he) fun t ht => ?_
  have h := I.slice_cont ha ht
  have hu := I.connection_six C ht
  have hh := scalar_holder (μ := I.cut.sliceMeasure t) (p := 6) (q := 6) (r := 3)
    h.aestronglyMeasurable h.aestronglyMeasurable
  have hv := scalar_holder (μ := I.cut.sliceMeasure t) (p := 3) (q := 6) (r := 2)
    (h.mul h).aestronglyMeasurable (I.slice_cont he ht).aestronglyMeasurable
  exact hv.trans ((mul_le_mul' (hh.trans (mul_le_mul' hu hu)) (hz _ ht)).trans_eq (by simp))

end Family.Base
end Curvature.Registration
