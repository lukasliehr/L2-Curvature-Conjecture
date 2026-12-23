import Curvature.Geometry.GlobalChart.Leaf
import Curvature.Recovery.ArrayDual.Energy
import Curvature.Recovery.ArrayDual.Scalar

/-!
# Leaf energy and the measures on a comparable product

`st:fd171-2:measures`. The slab `[0,s] × ℝ³` carries smooth metrics with `Λ⁻¹ ≤ g ≤ Λ` and a
smooth lapse in `[1/2,1]`. Each leaf is complete, since the length distance lies between multiples
of the Euclidean one, and has the Sobolev constant `C_S = (4/√3) Λ^(3/2)`. The leaf completion of
the real tests is the energy space `E`, with the constants `Λ^(±5/4)`. The norms in `L²(dV)`,
`dV = n dt dμ_t`, and in `L²_t L²` differ by at most the factor `√2` for Borel arrays, also at the
value infinity. The extended negative-order norm of a smooth function is Borel in time.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Optical.Lapse

open AngularGeometry (NormalSlab)
open Bel (ChartPoint ChartSpace ChartSmooth)
open Framed (len regular)
open GlobalChart (sobolevFactor)
open Harmonic (X)
open ProductSlab (leafGradient leafValue leaf_sobolev testElement_sizes leaf_sizes testElement)
open Recovery.ArrayDual
open Restart.Completed (Elliptic leafVolume)
open Sobolev (ScalarEnergy classicalGradient)
open Sobolev.Homogeneous (Test)
open TransportCap (square_norm)

variable {s t Λ : ℝ} {ι : Type*} [Fintype ι]

namespace Fields

/-- Smooth metrics with `Λ⁻¹ ≤ g ≤ Λ` and a smooth lapse in `[1/2,1]` on `[0,s] × ℝ³`, up to the
caps. -/
structure Comparison (B : Fields s) (Λ : ℝ) : Prop extends B.MetricFamily where
  one : 1 ≤ Λ
  smooth_n : ChartSmooth (slab s) B.n
  comparison : ∀ z ∈ slab s, ∀ v, Λ⁻¹ * ‖v‖^2 ≤ B.g z v v ∧ B.g z v v ≤ Λ * ‖v‖^2
  lapse : ∀ z ∈ slab s, B.n z ∈ Icc (1/2:ℝ) 1

variable (B : Fields s)

/-- The metric of the leaf at the time `t` as a field on `ℝ³`. -/
def leafField (t : ℝ) : BilinearField 𝓘(ℝ,X) X := fun x => B.g (t,x)

/-- The volume `dV = n dt dμ_t` on the slab. -/
def dV : Measure ChartPoint :=
  ((volume.restrict (Icc 0 s)).prod volume).withDensity fun z =>
    ENNReal.ofReal (B.n z * B.density z)

/-- The norm `‖U‖` in `L²(dV)` of a finite array. -/
def bulk (U : ι → ChartPoint → ℝ) : ℝ≥0∞ := eLpNorm (len U) 2 B.dV

variable {B}

/-! ### The leaves -/

section Leaves

variable (H : B.MetricFamily)
include H

theorem MetricFamily.riemannian (ht : t ∈ Icc 0 s) : IsRiemannian 𝓘(ℝ,X) (B.leafField t) :=
  (NormalSlab.ofSpace (J := Time.Domain.closedInterval H.length) (by simp) (fun _ => 1) B.g
    (fun _ _ => Slab.germ_iff.mpr
      ⟨univ,fun _ => 1,isOpen_univ,mem_univ _,contDiff_const.contDiffOn,fun _ _ => rfl⟩)
    (fun z hz => by
      obtain ⟨g,D,ho,hzD,hg,he⟩ := H.smooth z hz
      exact Slab.germ_iff.mpr ⟨D,g,ho,hzD,hg,he⟩)
    (fun _ _ => one_pos) (fun z hz => H.symmetric z hz) fun _ hz => H.positive hz).riemannian t ht

theorem MetricFamily.leaf_metricOn (ht : t ∈ Icc 0 s) :
    Chart.IsMetricOn (H.leafAt ht).G univ where
  isOpen := isOpen_univ
  smooth := ((regular H.smooth).comp (contDiff_prodMk_right t).contDiffOn
    fun _ _ => ⟨ht,mem_univ _⟩)
  symm x _ := H.symmetric (t,x) ⟨ht,mem_univ x⟩
  invertible x _ := ((H.riemannian ht).invertible x)

end Leaves

section Energy

variable (H : B.Comparison Λ)
include H

theorem Comparison.elliptic {z : ChartPoint} (hz : z ∈ slab s) : Elliptic (B.g z) Λ :=
  ⟨H.symmetric z hz,H.one,fun v => (H.comparison z hz v).1,fun v => (H.comparison z hz v).2⟩

/-- The length distance of every leaf is complete. -/
theorem Comparison.leaf_complete (ht : t ∈ Icc 0 s) : (H.riemannian ht).LengthComplete :=
  (ComparableCoordinates.complete (H.riemannian ht) H.one
    fun x v => H.comparison (t,x) ⟨ht,mem_univ x⟩ v).2.2.2.2

/-- The Sobolev inequality of a leaf on the energy space. -/
theorem Comparison.energy_sobolev (ht : t ∈ Icc 0 s) (v : ScalarEnergy) :
    eLpNorm (ScalarEnergy.value v) 6 (B.leaf t) ≤ ENNReal.ofReal (sobolevFactor Λ) *
      leafGradient (fun x => B.g (t,x)) v := by
  have h := leaf_sobolev (G := fun x => B.g (t,x)) (fun x => H.elliptic ⟨ht,mem_univ x⟩) v
  rwa [leafValue,H.leafVolume_eq ht] at h

/-- The Sobolev inequality of a leaf on real tests, with `C_S = (4/√3) Λ^(3/2)`. -/
theorem Comparison.sobolev (ht : t ∈ Icc 0 s) (φ : Test ℝ) :
    eLpNorm φ 6 (B.leaf t) ≤ ENNReal.ofReal (4 / √3 * Λ ^ (3/2:ℝ)) * B.gradSize t φ := by
  have h := leaf_sobolev (G := fun x => B.g (t,x)) (fun x => H.elliptic ⟨ht,mem_univ x⟩)
    (ProductSlab.energy (testElement ℝ φ))
  rw [(leaf_sizes _).1,(leaf_sizes _).2,LinearEquiv.symm_apply_apply,(testElement_sizes φ).1,
    (testElement_sizes φ).2,H.leafVolume_eq ht] at h
  exact h

/-- The leaf completion of the real tests is the energy space `E`. -/
def Comparison.leafSpace (ht : t ∈ Icc 0 s) :
    GradientCompletion ℝ (H.leafAt ht) ≃ₗ[ℝ] ScalarEnergy :=
  leafEnergy (M := H.leafAt ht) (fun x => H.elliptic ⟨ht,mem_univ x⟩) (H.leaf_metricOn ht)

omit H in
/-- The identification fixes the tests with their gradients. -/
theorem Comparison.leafSpace_test (H : B.Comparison Λ) (ht : t ∈ Icc 0 s) (φ : Test ℝ) :
    ScalarEnergy.value (H.leafSpace ht (toCompletion ℝ (H.leafAt ht) φ)) =ᵐ[volume] φ ∧
      ScalarEnergy.gradient (H.leafSpace ht (toCompletion ℝ (H.leafAt ht) φ)) =ᵐ[volume]
        classicalGradient φ :=
  leafEnergy_test (M := H.leafAt ht) _ _ φ

omit H in
/-- The norm of the leaf completion is the leaf size of the weak gradient. -/
theorem Comparison.leafSpace_size (H : B.Comparison Λ) (ht : t ∈ Icc 0 s)
    (w : GradientCompletion ℝ (H.leafAt ht)) :
    leafGradient (fun x => B.g (t,x)) (H.leafSpace ht w) = ‖w‖ₑ :=
  leafEnergy_size (M := H.leafAt ht) _ _ w

/-- The leaf size of the weak gradient is comparable to the Cartesian one with the constants
`Λ^(±5/4)`. -/
theorem Comparison.gradient_bounds (ht : t ∈ Icc 0 s) (v : ScalarEnergy) :
    ENNReal.ofReal (Λ ^ (-(5/4):ℝ)) * eLpNorm (ScalarEnergy.gradient v) 2 volume ≤
        leafGradient (fun x => B.g (t,x)) v ∧
      leafGradient (fun x => B.g (t,x)) v ≤
        ENNReal.ofReal (Λ ^ (5/4:ℝ)) * eLpNorm (ScalarEnergy.gradient v) 2 volume :=
  leafGradient_bounds (M := H.leafAt ht) (fun x => H.elliptic ⟨ht,mem_univ x⟩) v

end Energy

/-! ### The volume of the slab -/

section Volume

omit [Fintype ι] in
theorem slab_aemeasurable {W : Type*} [MeasurableSpace W] [Nonempty W] {f : ChartPoint → W}
    (hf : Measurable ((slab s).restrict f)) :
    AEMeasurable f ((volume.restrict (Icc 0 s)).prod volume) := by
  have h : (volume.restrict (Icc 0 s)).prod (volume : Measure ChartSpace) =
      (volume.prod volume).restrict (slab s) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure ChartSpace))]
    exact Measure.prod_restrict _ _
  rw [h]
  exact (aemeasurable_restrict_iff_comap_subtype
    (measurableSet_Icc.prod MeasurableSet.univ)).mpr hf.aemeasurable

theorem slice_measurable {W : Type*} [MeasurableSpace W] {f : ChartPoint → W}
    (hf : Measurable ((slab s).restrict f)) (ht : t ∈ Icc 0 s) :
    Measurable fun x : ChartSpace => f (t,x) :=
  hf.comp (g := (slab s).restrict f)
    (f := fun x : ChartSpace => (⟨(t,x),ht,mem_univ x⟩ : slab s))
    ((measurable_const.prodMk measurable_id).subtype_mk)

variable (H : B.MetricFamily)
include H

theorem MetricFamily.density_measurable : Measurable ((slab s).restrict B.density) :=
  (continuousOn_iff_continuous_restrict.mp H.density_continuous).measurable

theorem MetricFamily.lintegral_leaf (ht : t ∈ Icc 0 s) {f : ChartPoint → ℝ≥0∞}
    (hf : Measurable ((slab s).restrict f)) :
    ∫⁻ x, f (t,x) ∂B.leaf t = ∫⁻ x, ENNReal.ofReal (B.density (t,x)) * f (t,x) := by
  rw [leaf,lintegral_withDensity_eq_lintegral_mul _
    (slice_measurable H.density_measurable ht).ennreal_ofReal (slice_measurable hf ht)]
  rfl

/-- The integral for `dV` as an iterated integral over the time and the leaves. -/
theorem MetricFamily.lintegral_dV (hn : Measurable ((slab s).restrict B.n))
    {f : ChartPoint → ℝ≥0∞} (hf : Measurable ((slab s).restrict f)) :
    ∫⁻ z, f z ∂B.dV =
      ∫⁻ t in Icc 0 s, ∫⁻ x, ENNReal.ofReal (B.n (t,x)) * f (t,x) ∂B.leaf t := by
  have hd : AEMeasurable (fun z => ENNReal.ofReal (B.n z * B.density z))
      ((volume.restrict (Icc 0 s)).prod volume) :=
    ((slab_aemeasurable hn).mul (slab_aemeasurable H.density_measurable)).ennreal_ofReal
  rw [dV,lintegral_withDensity_eq_lintegral_mul₀ hd (slab_aemeasurable hf),
    lintegral_prod _ (hd.mul (slab_aemeasurable hf))]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hm : Measurable ((slab s).restrict fun z => ENNReal.ofReal (B.n z) * f z) :=
    hn.ennreal_ofReal.mul hf
  rw [H.lintegral_leaf ht hm]
  refine lintegral_congr fun x => ?_
  change ENNReal.ofReal (B.n (t,x) * B.density (t,x)) * f (t,x) = _
  rw [ENNReal.ofReal_mul' (show 0 ≤ B.density (t,x) from Real.sqrt_nonneg _),
    mul_comm (ENNReal.ofReal (B.n (t,x))),mul_assoc]

end Volume

section Norms

variable (H : B.Comparison Λ) {U : ι → ChartPoint → ℝ} (hU : BorelArray s U)
include H

theorem Comparison.lapse_measurable : Measurable ((slab s).restrict B.n) :=
  (continuousOn_iff_continuous_restrict.mp (regular H.smooth_n).continuousOn).measurable

include hU

omit H in
theorem len_measurable : Measurable ((slab s).restrict (len U)) :=
  Measurable.sqrt (Finset.measurable_fun_sum _ fun i _ => (hU i).pow_const 2)

theorem Comparison.bulk_sq : B.bulk U ^ 2 =
    ∫⁻ t in Icc 0 s, ∫⁻ x, ENNReal.ofReal (B.n (t,x)) * ‖len U (t,x)‖ₑ ^ 2 ∂B.leaf t := by
  rw [bulk,square_norm]
  exact H.lintegral_dV H.lapse_measurable ((len_measurable hU).enorm.pow_const 2)

omit H hU in
theorem mixed_sq : B.mixed 2 2 U ^ 2 =
    ∫⁻ t in Icc 0 s, ∫⁻ x, ‖len U (t,x)‖ₑ ^ 2 ∂B.leaf t := by
  rw [mixed_leafSize,square_norm]
  simp only [enorm_eq_self]
  exact lintegral_congr fun t => square_norm _

/-- The norms in `L²(dV)` and in `L²_t L²` of a Borel array, also at the value infinity. -/
theorem Comparison.bulk_bounds :
    B.bulk U ≤ B.mixed 2 2 U ∧ B.mixed 2 2 U ≤ ENNReal.ofReal √2 * B.bulk U := by
  have hs : ENNReal.ofReal √2 ^ 2 = 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt two_pos.le,ENNReal.ofReal_ofNat]
  constructor
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
    rw [H.bulk_sq hU,mixed_sq]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => lintegral_mono fun x => ?_
    exact mul_le_of_le_one_left bot_le
      (ENNReal.ofReal_le_one.mpr (H.lapse (t,x) ⟨ht,mem_univ x⟩).2)
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
    rw [mul_pow,hs,H.bulk_sq hU,mixed_sq,← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_mono fun x => ?_
    have hn : (1:ℝ≥0∞) ≤ 2 * ENNReal.ofReal (B.n (t,x)) := by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul two_pos.le,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(H.lapse (t,x) ⟨ht,mem_univ x⟩).1])
    calc ‖len U (t,x)‖ₑ ^ 2 = 1 * ‖len U (t,x)‖ₑ ^ 2 := (one_mul _).symm
      _ ≤ 2 * ENNReal.ofReal (B.n (t,x)) * ‖len U (t,x)‖ₑ ^ 2 := by gcongr
      _ = _ := mul_assoc _ _ _

end Norms

end Fields

end Curvature.Optical.Lapse
