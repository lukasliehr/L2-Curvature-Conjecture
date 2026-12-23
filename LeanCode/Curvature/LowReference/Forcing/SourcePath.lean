import Curvature.Optical.Lapse.Potential.Paths
import Curvature.ProductSlab.ShortWave.Slices
import Curvature.Recovery.ArrayDual.Measures
import Curvature.Recovery.Entry.EnergySlice
import Curvature.Sobolev.ComplexTests
import Curvature.Strategy.Framed.Product

/-!
# Continuous paths of real slices in the source space

For `st:fd180-2:forcing`. The inclusion of the real scalar energy space in `Ḣ¹(ℝ³;ℂ)` is
continuous. So a function on the closed slab whose slices form a continuous path in the real
energy space gives an element of `𝔉 = L²([0,S],dt;Ḣ¹)` in the `L⁶(dx)` realization of its slices.
Its intrinsic source norm is the norm in `L²(dV)` of the frame gradient.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Framed (len)
open NormalizedPhase.Interval
open ProductSlab (HomForcing stripTime)
open Restart.Completed (HomOne gradientL gradientL_apply length leafVolume leafVolume_ac)
open Sobolev (Gradient HasWeakGradient ScalarEnergy axis)
open Sobolev.Homogeneous (Gradients exists_representative)
open TransportCap (square_norm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S m : ℝ} {f : ChartPoint → ℝ}

/-! ### The complex inclusion -/

/-- The componentwise inclusion of the real arrays in the complex ones. -/
def complexArray : Gradient 3 ℝ →L[ℝ] Gradient 3 ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => ((v i : ℝ) : ℂ)
      map_add' := fun v w => by
        ext i
        exact Complex.ofReal_add _ _
      map_smul' := fun c v => by
        ext i
        exact Complex.ofReal_mul _ _ }

theorem complexArray_apply (v : Gradient 3 ℝ) (i : Fin 3) : complexArray v i = ((v i : ℝ) : ℂ) :=
  rfl

/-- The inclusion of the real scalar energy space in the complex one. -/
def complexEnergy : ScalarEnergy →L[ℝ] HomOne :=
  ((ContinuousLinearMap.adjoint gradientL.toContinuousLinearMap).restrictScalars ℝ).comp
    ((complexArray.compLpL 2 volume).comp ScalarEnergy.gradient)

theorem complexEnergy_value (v : ScalarEnergy) :
    (complexEnergy v).value =ᵐ[volume] fun x => ((ScalarEnergy.value v x : ℝ) : ℂ) := by
  have hv : HasWeakGradient ⊤ (ScalarEnergy.value v) (ScalarEnergy.gradient v) :=
    (ScalarEnergy.mem_iff _ _).mp v.property
  have hw : HasWeakGradient ⊤ (fun x => ((ScalarEnergy.value v x : ℝ) : ℂ))
      fun x => complexArray (ScalarEnergy.gradient v x) :=
    ⟨Complex.ofRealCLM.locallyIntegrableOn_comp hv.1,
      fun j => (hv.2 j).postcomp Complex.ofRealCLM⟩
  obtain ⟨u,h₁,h₂⟩ := exists_representative ℂ hw
    (Complex.ofRealCLM.comp_memLp' (Lp.memLp (ScalarEnergy.value v)))
    (complexArray.comp_memLp' (Lp.memLp (ScalarEnergy.gradient v)))
  have hg : complexArray.compLpL 2 volume (ScalarEnergy.gradient v) = gradientL u := by
    refine Lp.ext ((complexArray.coeFn_compLpL _).trans ?_)
    rw [gradientL_apply]
    exact h₂.symm
  have hT := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self
    gradientL.toContinuousLinearMap).mp gradientL.norm_map
  have he : complexEnergy v = u :=
    (congrArg (ContinuousLinearMap.adjoint gradientL.toContinuousLinearMap) hg).trans
      (congrArg (fun L : HomOne →L[ℂ] HomOne => L u) hT)
  rw [he]
  exact h₁

/-! ### Elements of the source space -/

/-- The element F of `𝔉` is the real function f of the product, in the `L⁶(dx)` realization of
the slices at almost every time. -/
def Realizes (F : HomForcing 0 S) (f : ChartPoint → ℝ) : Prop :=
  ∀ᵐ t ∂stripTime 0 S, (F t).value =ᵐ[volume] fun x => ((f (t,x) : ℝ) : ℂ)

/-- The realization determines the element of the source space. -/
theorem Realizes.unique {F F' : HomForcing 0 S} (h : Realizes F f) (h' : Realizes F' f) :
    F = F' := by
  refine Lp.ext ?_
  filter_upwards [h,h'] with t h₁ h₂
  exact Subtype.ext (Lp.ext (h₁.trans h₂.symm))

/-- A continuous path of real slices in the energy space gives a continuous path in the complex
one and an element of the source space. -/
theorem EnergyCurve.exists_source (h : EnergyCurve S f) :
    ∃ (y : ℝ → HomOne) (F : HomForcing 0 S), ContinuousOn y (Icc 0 S) ∧
      (∀ t ∈ Icc 0 S, (y t).value =ᵐ[volume] fun x => ((f (t,x) : ℝ) : ℂ)) ∧
        F =ᵐ[stripTime 0 S] y ∧ Realizes F f := by
  obtain ⟨u,hu,hv⟩ := h
  have hy : ContinuousOn (fun t => complexEnergy (u t)) (Icc 0 S) :=
    complexEnergy.continuous.comp_continuousOn hu
  have hs (t : ℝ) (ht : t ∈ Icc 0 S) :
      (complexEnergy (u t)).value =ᵐ[volume] fun x => ((f (t,x) : ℝ) : ℂ) :=
    (complexEnergy_value (u t)).trans ((hv t ht).1.mono fun x hx => congrArg Complex.ofReal hx)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hm : MemLp (fun t => complexEnergy (u t)) 2 (stripTime 0 S) :=
    MemLp.of_bound (hy.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono hC)
  refine ⟨_,hm.toLp _,hy,hs,hm.coeFn_toLp,?_⟩
  filter_upwards [hm.coeFn_toLp,ae_restrict_mem measurableSet_Icc] with t h₁ ht
  rw [h₁]
  exact hs t ht

/-! ### The intrinsic source norm -/

/-- The length of a real covector does not change under the complex inclusion. -/
theorem length_complex {B : Chart.Form ChartSpace} {b : Basis (Fin 3) ℝ ChartSpace}
    (hb : Observer.OrthoFrame B.toBilinForm b) (U : ChartSpace →L[ℝ] ℝ) :
    length B (Complex.ofRealCLM.comp U) = length B U := by
  rw [Restart.Completed.length_values hb,Restart.Completed.length_values hb,
    EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (Complex.norm_real _))

namespace NormalData

variable (D : NormalData S m)

theorem product_leaf {t : ℝ} (ht : t ∈ Icc 0 S) : D.product.leaf t = fun x => D.g (t,x) := by
  funext x
  rw [D.product.leaf_apply D.product.full ht]
  exact congrFun (D.product_metric ⟨t,ht⟩) x

theorem product_lapse {t : ℝ} (ht : t ∈ Icc 0 S) (x : ChartSpace) :
    D.product.lapseAt (t,x) = D.n (t,x) := by
  have h : D.product.nearest t = (⟨t,ht⟩ : D.times) := projIcc_of_mem D.product.pos.le ht
  rw [ProductSlab.Framed.lapseAt]
  refine (congrArg (fun r : D.times => lapse Optical.NormalizedPhase.Interval.model D.field
    (NormalizedPhase.Product.cutClock D.times) (r,x)) h).trans ?_
  exact D.slabMetric.lapse_eq (⟨t,ht⟩,x)

/-- The square of the norm in `L²(dV)` of a smooth array. -/
theorem bulk_square {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S)) : D.bulk U ^ 2 =
      ∫⁻ t in Icc 0 S, ∫⁻ x, ENNReal.ofReal (D.n (t,x)) * ‖len U (t,x)‖ₑ ^ 2 ∂D.leaf t := by
  rw [Fields.bulk,square_norm,D.metricFamily.lintegral_dV
    (continuousOn_iff_continuous_restrict.mp D.lapse_smooth.continuousOn).measurable]
  exact (Fields.len_measurable (.of_continuous fun i => (hU i).continuousOn)).enorm.pow_const 2

/-- The source norm of a smooth real function is the norm in `L²(dV)` of its frame gradient. -/
theorem homNorm_bulk (hf : ContDiffOn ℝ ∞ f (slab S)) {F : HomForcing 0 S} (h : Realizes F f) :
    D.product.homNorm D.product.full F = D.bulk (D.ds f) := by
  suffices he : D.product.homNorm D.product.full F ^ 2 = D.bulk (D.ds f) ^ 2 from
    le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp he.le)
      ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp he.ge)
  rw [ProductSlab.Framed.homNorm_sq,D.bulk_square fun i => D.ds_smooth hf i]
  refine lintegral_congr_ae ?_
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with t hv ht
  have hc : ContDiff ℝ ∞ fun x : ChartSpace => ((f (t,x) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Framed.slice_smooth hf ht)
  have hd := ProductSlab.FixedPhase.differential_classical (hc.of_le (by simp)) hv
  rw [ProductSlab.Framed.homSlice,D.product_leaf ht,D.metricFamily.leafVolume_eq ht]
  have ha : ∀ᵐ x ∂D.leaf t, Restart.Completed.differential (F t) x =
      fderiv ℝ (fun x : ChartSpace => ((f (t,x) : ℝ) : ℂ)) x := by
    rw [← D.metricFamily.leafVolume_eq ht]
    exact leafVolume_ac.ae_le hd
  refine lintegral_congr_ae (ha.mono fun x hx => ?_)
  have hz : (t,x) ∈ slab S := ⟨ht,mem_univ x⟩
  have hl : length (D.g (t,x)) (Restart.Completed.differential (F t) x) = len (D.ds f) (t,x) := by
    rw [hx,← D.length_slice hf ht x,← length_complex (D.leafFrame_ortho hz)]
    refine congrArg (length (D.g (t,x))) ?_
    exact (Complex.ofRealCLM.hasFDerivAt.comp x
      ((Framed.slice_smooth hf ht).differentiable (by simp) x).hasFDerivAt).fderiv
  change ENNReal.ofReal (D.product.lapseAt (t,x)) *
    ‖length (D.g (t,x)) (Restart.Completed.differential (F t) x)‖ₑ ^ 2 = _
  rw [hl,D.product_lapse ht]

end NormalData

end Curvature.Optical.Lapse
