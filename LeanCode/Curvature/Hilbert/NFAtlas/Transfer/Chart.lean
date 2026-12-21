import Curvature.Hilbert.NFAtlas.Basic
import Curvature.ClassicalLapse.MetricComparison
import Curvature.Green.Comparison.Norm

/-!
# Transferring intrinsic bounds to the original smaller charts

The metric contribution is computed at the time of the tensor.
For the volume contribution we first use maximality and then use
the base-time metric, retaining the factor `c ^ (3/4)`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.NFAtlas.Transfer

open Harmonic (X volumeMeasure)
open Weighted (vol)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))

include ht in
theorem scalar (f : M → ℝ) :
    eLpNorm (f ∘ (A.chart i).symm) 2 (vol (Ω i)) ≤
      ENNReal.ofReal (F.c ^ (3/4:ℝ)) * eLpNorm f 2 (volumeMeasure (F.metric t ht)) := by
  have h := ((F.comparison i).scalar (F.metric 0 F.base_mem) (A.atlas i)
    (A.chart i).open_source.measurableSet.nullMeasurableSet f 2).2
  rw [(A.chart i).image_source_eq_target,ENNReal.toReal_ofNat,
    show (2:ℝ)*2 = 4 by norm_num] at h
  rw [F.measure_eq t ht]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono (A.subset i) le_rfl)).trans
    (h.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _))

theorem chart {r : ℕ} (T : Tensor.Field X M 0 r) {B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ x, (F.metric t ht).tensorNorm (T x) ≤ B)
    (h₂ : (F.metric t ht).tensorL2 T ≤ ENNReal.ofReal B) :
    Bounded (Ω i) ((F.c*F.C) ^ ((r:ℝ)/2) * (F.c ^ (3/4:ℝ) * B)) (A.components T i) := by
  let f := fun x => (F.metric t ht).tensorNorm (T x)
  let L := (F.c * F.C) ^ ((r:ℝ)/2)
  have hc := zero_lt_one.trans_le F.one
  have hL : 0 ≤ L := Real.rpow_nonneg (mul_nonneg hc.le (zero_le_one.trans F.one_le_C)) _
  have he (y) (hy : y ∈ Ω i) : ‖A.components T i y‖ ≤ L * (f ∘ (A.chart i).symm) y := by
    simpa only [zero_add,L,f,Function.comp_apply] using (F.tensor t ht i y (A.subset i hy) T).2
  refine ⟨fun y hy => (he y hy).trans (mul_le_mul_of_nonneg_left ?_ hL),?_⟩
  · exact (hpoint _).trans (le_mul_of_one_le_left hB (Real.one_le_rpow F.one (by norm_num)))
  · have hb : ∀ᵐ y ∂vol (Ω i), ‖A.components T i y‖ ≤ L * ‖(f ∘ (A.chart i).symm) y‖ := by
      filter_upwards [ae_restrict_mem (Ω i).isOpen.measurableSet] with y hy
      rw [Real.norm_of_nonneg (show 0 ≤ (f ∘ (A.chart i).symm) y from Real.sqrt_nonneg _)]
      exact he y hy
    rw [ENNReal.ofReal_mul hL,ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 2).trans (mul_le_mul_right
      ((scalar F t ht i f).trans (mul_le_mul_right h₂ _)) _)

def scale (W : ℝ) := Real.exp (2*W*W)
def sobolev (W : ℝ) := W * √(scale W)
def cost (q : ℕ) (W B : ℝ) :=
  (W * scale W) ^ (((q+3:ℕ):ℝ)/2) * (W ^ (3/4:ℝ) * B)

variable {F} {q : ℕ} {W : ℝ}

theorem scale_le (h : F.Limited q W) : F.C ≤ scale W := by
  rw [Family.C,sub_zero,scale,Real.exp_le_exp]
  have hw := zero_le_one.trans h.one
  exact mul_le_mul (mul_le_mul_of_nonneg_left h.time (by norm_num)) h.kinetic F.K_nonneg
    (mul_nonneg (by norm_num) hw)

theorem sobolev_le (h : F.Limited q W) : F.S ≤ sobolev W :=
  mul_le_mul h.sobolev (Real.sqrt_le_sqrt (scale_le h)) (Real.sqrt_nonneg _) (zero_le_one.trans h.one)

theorem bounded (h : F.Limited q W) {r : ℕ} (hr : r ≤ q+3) (T : Tensor.Field X M 0 r)
    {B : ℝ} (hB : 0 ≤ B) (hpoint : ∀ x, (F.metric t ht).tensorNorm (T x) ≤ B)
    (h₂ : (F.metric t ht).tensorL2 T ≤ ENNReal.ofReal B) :
    Bounded (Ω i) (cost q W B) (A.components T i) := by
  obtain ⟨hp,he⟩ := chart F t ht i T hB hpoint h₂
  have hc := zero_le_one.trans F.one
  have hw := zero_le_one.trans h.one
  have hC := zero_le_one.trans F.one_le_C
  have hk := hC.trans (scale_le h)
  have hu : (F.c*F.C) ^ ((r:ℝ)/2) * (F.c ^ (3/4:ℝ) * B) ≤ cost q W B := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le F.one F.one_le_C)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by norm_num))).trans
        (Real.rpow_le_rpow (mul_nonneg hc hC) (mul_le_mul h.constant (scale_le h) hC hw)
          (by positivity))
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hc h.constant (by norm_num)) hB
  exact ⟨fun y hy => (hp y hy).trans hu,he.trans (ENNReal.ofReal_le_ofReal hu)⟩

end Curvature.ClassicalLapse.NFAtlas.Transfer
