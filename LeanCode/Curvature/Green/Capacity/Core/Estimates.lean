import Curvature.Green.Capacity.Core.Geometry

/-!
# Comparing the two norms on the annulus

For `st:green:core-capacity`, use the exterior gradient without
extending by zero at the inner boundary. The differential is
pulled back at the original chart point.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Weighted (exterior)
open Sobolev (classicalGradient)
open Hilbert.ManifoldEnergy (tests smooth)
open Capacity
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace Capacity

def gradientSize (hg : IsRiemannian I g) (u : tests M) :=
  (eLpNorm (hg.differentialNorm u.val) 2 (volumeMeasure hg)).toReal

theorem gradientSize_eq (hg : IsRiemannian I g) (u : tests M) :
    ENNReal.ofReal (gradientSize hg u) =
      eLpNorm (hg.differentialNorm u.val) 2 (volumeMeasure hg) :=
  ENNReal.ofReal_toReal (LapseEnergy.test_mem hg u).2.ne

theorem Chain.centered {ι : Type*} [Fintype ι] (P : Chain g ι) (hg : IsRiemannian I g)
    (u : tests M) {E : Set M} (hs : E ⊆ P.region) :
    eLpNorm (fun x => u.val x - (P.patch P.first).mean u.val) 2
        ((volumeMeasure hg).restrict E) ≤
      ENNReal.ofReal (P.cost hg * gradientSize hg u) := by
  rw [ENNReal.ofReal_mul (P.cost_nonneg hg),gradientSize_eq]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)).trans
    ((P.poincare hg ((smooth u).of_le (by simp))).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _))

end Capacity

namespace AEEnds

variable [ConnectedSpace M] {N : ℕ} {R₀ Λ : ℝ} (A : AEEnds hg N R₀ Λ)
    (u : tests M)

def read (i : Fin N) := u.val ∘ (A.chart i).symm

theorem exterior_gradient (i : Fin N) {a : ℝ} (ha : R₀ < a) :
    eLpNorm (classicalGradient (A.read u i)) 2 (volume.restrict (exterior a)) ≤
      ENNReal.ofReal (Λ^(5/4:ℝ) * gradientSize hg u) := by
  let χ := A.chart i
  have ht : (exterior a : Set X) ⊆ χ.target := fun _ hx => (A.mem_target i).mpr (ha.trans hx)
  have he : χ '' endTail χ a = (exterior a : Set X) := by
    rw [A.tail_image i ha.le]
    exact χ.image_symm_image_of_subset_target ht
  have h := (A.comparison i).mono (show endTail χ a ⊆ (A.chart i).source from inter_subset_left)
  have hc := (h.covector_l2 hg (A.atlas i)
    (endTail_open _ _).measurableSet.nullMeasurableSet (mvfderiv I u.val)).2
  have hh : classicalGradient (A.read u i) =ᵐ[volume.restrict (exterior a)]
      Green.entries χ (mvfderiv I u.val) :=
    (ae_restrict_mem (exterior a).isOpen.measurableSet).mono fun _ hx =>
      chart_gradient (A.atlas i) ((smooth u).of_le (by simp)) (ht hx)
  rw [he,funext (LapseEnergy.energy_length hg u.val)] at hc
  rw [eLpNorm_congr_ae hh,ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans A.one) _),
    gradientSize_eq]
  exact hc.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

omit [MeasurableSpace M] [BorelSpace M] in
theorem read_continuous : ContinuousOn (A.read u A.distinguished) (shell (R R₀-1) (R R₀+1)) :=
  (A.chart_smooth A.distinguished u).continuousOn.mono (A.shell_sub A.distinguished (lower_radius _))

theorem ring_size :
    eLpNorm (A.read u A.distinguished) 2 (volume.restrict (ringSet R₀)) ≤
      ENNReal.ofReal (√(2*R R₀) * (Λ^(5/4:ℝ) * gradientSize hg u)) := by
  let f := A.read u A.distinguished
  let a := R R₀-1
  let μ : Measure X := volume.restrict (exterior a : Set X)
  have hR : 0 < R R₀ := by unfold R; linarith [A.radius]
  have hΛ := zero_lt_one.trans_le A.one
  have hs : 0 ≤ gradientSize hg u := ENNReal.toReal_nonneg
  have hd := A.exterior_gradient u A.distinguished (lower_radius _)
  have hm : MemLp (classicalGradient f) 2 μ :=
    ⟨((Cube.continuous_gradient A.ringChart.open_target (A.chart_smooth A.distinguished u)).mono
      (show (exterior a : Set X) ⊆ A.ringChart.target from fun _ hx =>
        (A.mem_target _).mpr ((lower_radius _).trans hx))).aestronglyMeasurable
          (exterior a).isOpen.measurableSet,hd.trans_lt ENNReal.ofReal_lt_top⟩
  have hv : MemLp f 2 (volume.restrict (ringSet R₀)) :=
    (compact_mem shell_compact (A.read_continuous u) _).mono_measure
      (Measure.restrict_mono_set _ annulus_sub)
  have he := (A.end_trace A.distinguished u (lower_radius _) (increasing _)).2.2.2
  rw [show ((R R₀+1)^2 - (R R₀-1)^2)/2 = 2*R R₀ by ring] at he
  rw [← ENNReal.ofReal_toReal hv.2.ne]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),norm_two_sq hv]
  simp only [Real.norm_eq_abs]
  exact he.trans (mul_le_mul_of_nonneg_left ((norm_two_sq hm).symm.trans_le
    (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal (by positivity) hd) _))
      (by positivity))

theorem ring_centered {ι : Type*} [Fintype ι] (P : Chain g ι) (hs : A.band ⊆ P.region) :
    eLpNorm (fun x => A.read u A.distinguished x - (P.patch P.first).mean u.val) 2
      (volume.restrict (ringSet R₀)) ≤
      ENNReal.ofReal (Λ^(3/4:ℝ) * (P.cost hg * gradientSize hg u)) := by
  have h := (A.comparison A.distinguished).mono A.band_sub
  have hc := (h.scalar hg (A.atlas _) A.band_open.measurableSet.nullMeasurableSet
    (fun x => u.val x - (P.patch P.first).mean u.val) 2).2
  erw [A.band_image,show 3/(2*(2:ℝ≥0∞).toReal)=3/4 by norm_num] at hc
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans A.one) _)]
  exact hc.trans (mul_le_mul_right (P.centered hg u hs) _)

end AEEnds
end Curvature.Green
