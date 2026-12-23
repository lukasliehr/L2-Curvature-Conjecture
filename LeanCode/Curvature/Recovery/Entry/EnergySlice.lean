import Curvature.Recovery.ArrayDual.Dual
import Curvature.Recovery.Entry.Principal

/-!
# Slices in the energy space

For `st:fd171-2:energy`. The slice `f(t)` of a smooth function belongs to `E` when it is the
`L⁶(dx)` function of an element of the scalar energy space. Its weak gradient is the classical one,
so the leaf Sobolev inequality holds for the frame derivatives, and compact smooth tests approximate
it in the gradient norm.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Framed (len slice_smooth)
open GlobalChart (sobolevFactor)
open ProductSlab (leafGradient)
open Recovery.ArrayDual (toCompletion dense_toCompletion)
open Restart.Completed (cov)
open Sobolev (ScalarEnergy HasWeakGradient classicalGradient)
open Sobolev.Homogeneous (Test)

variable {Λ s t : ℝ} {f : ChartPoint → ℝ} {v : ScalarEnergy}

/-- The slice at the time `t` is the function of an element of `E`, in the realization in
`L⁶(dx)`. -/
def EnergySlice (t : ℝ) (f : ChartPoint → ℝ) : Prop :=
  ∃ v : ScalarEnergy, ScalarEnergy.value v =ᵐ[volume] fun x : ChartSpace => f (t,x)

theorem EnergySlice.test (t : ℝ) (φ : Test ℝ) : EnergySlice t fun z => φ z.2 :=
  ⟨_,ProductSlab.energy_completion.2.2.2.2.1 φ⟩

theorem test_slab (s : ℝ) (φ : Test ℝ) : ContDiffOn ℝ ∞ (fun z : ChartPoint => φ z.2) (slab s) :=
  (φ.contDiff.comp contDiff_snd).contDiffOn

namespace Framed

variable (B : Framed s)

theorem fderiv_slice (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) (x : ChartSpace)
    (i : Fin 3) :
    fderiv ℝ (fun x : ChartSpace => f (t,x)) x (B.e i.succ (t,x)).2 = B.ds f i (t,x) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  have hd := AngularGeometry.NormalSlab.slice_deriv (J := B.times) (E := ChartSpace) (z := (t,x)) ht
    (hf.differentiableOn (by simp) _ hz)
  rw [hd.fderiv,B.ds_eq hz]
  rfl

/-- The metric length of the leaf differential is the square sum of the frame derivatives. -/
theorem length_slice (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) (x : ChartSpace) :
    Restart.Completed.length (B.g (t,x)) (fderiv ℝ (fun x : ChartSpace => f (t,x)) x) =
      len (B.ds f) (t,x) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ x⟩
  rw [Restart.Completed.length_values (B.leafFrame_ortho hz),EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [Real.norm_eq_abs,sq_abs]
  refine congrArg (· ^ 2) (Eq.trans ?_ (B.fderiv_slice hf ht x i))
  exact congrArg (fderiv ℝ (fun x : ChartSpace => f (t,x)) x) (B.leafFrame_apply hz i)

theorem gradSize_slice (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) :
    B.gradSize t (fun x => f (t,x)) = B.leafSize t 2 (B.ds f) :=
  congrArg (fun q => eLpNorm q 2 (B.leaf t)) (funext fun x => B.length_slice hf ht x)

variable {B} (H : B.Comparison Λ) (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s)
include H hf ht

/-- The leaf size of the weak gradient is the size of the frame derivatives. -/
theorem energy_gradient_size (hv : ScalarEnergy.value v =ᵐ[volume] fun x : ChartSpace => f (t,x)) :
    leafGradient (fun x => B.g (t,x)) v = B.leafSize t 2 (B.ds f) := by
  have h := (ProductSlab.leaf_representative (c := 0) ((slice_smooth hf ht).of_le (by simp))
    (u := v) (hv.symm.trans (.of_forall fun x => (add_zero _).symm))).2.2
  rw [← B.gradSize_slice hf ht,Fields.gradSize,leafGradient,H.leafVolume_eq ht]
  have hl : ScalarEnergy.gradient v =ᵐ[B.leaf t] classicalGradient fun x : ChartSpace => f (t,x) :=
    (withDensity_absolutelyContinuous _ _).ae_eq h
  refine eLpNorm_congr_ae (hl.mono fun x hx => ?_)
  change Restart.Completed.length (B.g (t,x)) (cov (ScalarEnergy.gradient v x)) = _
  rw [hx]
  exact congrArg _ (Restart.Completed.cov_arr _)

theorem energy_finite (hE : EnergySlice t f) : B.leafSize t 2 (B.ds f) < ⊤ := by
  obtain ⟨v,hv⟩ := hE
  rw [← energy_gradient_size H hf ht hv]
  exact (H.gradient_bounds ht v).2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp (ScalarEnergy.gradient v)).2)

/-- The Sobolev inequality of the leaf for the frame derivatives. -/
theorem energy_leaf_sobolev (hE : EnergySlice t f) : B.leafSize t 6 (fun _ : Unit => f) ≤
    ENNReal.ofReal (sobolevFactor Λ) * B.leafSize t 2 (B.ds f) := by
  obtain ⟨v,hv⟩ := hE
  have hl : ScalarEnergy.value v =ᵐ[B.leaf t] fun x : ChartSpace => f (t,x) :=
    (withDensity_absolutelyContinuous _ _).ae_eq hv
  rw [← energy_gradient_size H hf ht hv,Fields.leafSize_unit,← eLpNorm_congr_ae hl]
  exact H.energy_sobolev ht v

/-- A smooth function with finite sizes belongs to `E`. -/
theorem energy_of_finite (h₆ : B.leafSize t 6 (fun _ : Unit => f) < ⊤)
    (h₂ : B.leafSize t 2 (B.ds f) < ⊤) : EnergySlice t f := by
  have hs := slice_smooth hf ht
  have hs₁ : ContDiff ℝ 1 fun x : ChartSpace => f (t,x) := hs.of_le (by simp)
  have hw : HasWeakGradient ⊤ (fun x : ChartSpace => f (t,x))
      (classicalGradient fun x : ChartSpace => f (t,x)) :=
    ⟨hs₁.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn hs₁.contDiffOn _⟩
  have hc : Continuous fun x : ChartSpace =>
      Restart.Completed.length (B.g (t,x)) (fderiv ℝ (fun x : ChartSpace => f (t,x)) x) :=
    Recovery.ArrayDual.length_continuous (H.leafAt ht).continuous (H.leafAt ht).positive
      (hs₁.continuous_fderiv one_ne_zero)
  have hcov (x : ChartSpace) : cov (classicalGradient (fun x : ChartSpace => f (t,x)) x) =
      fderiv ℝ (fun x : ChartSpace => f (t,x)) x := Restart.Completed.cov_arr _
  have h₆' : MemLp (fun x : ChartSpace => f (t,x)) 6 (Restart.Completed.leafVolume
      fun x => B.g (t,x)) := by
    rw [H.leafVolume_eq ht]
    exact ⟨hs₁.continuous.aestronglyMeasurable,by rwa [Fields.leafSize_unit] at h₆⟩
  have h₂' : MemLp (fun x : ChartSpace => Restart.Completed.length (B.g (t,x))
      (cov (classicalGradient (fun x : ChartSpace => f (t,x)) x))) 2 (Restart.Completed.leafVolume
        fun x => B.g (t,x)) := by
    rw [H.leafVolume_eq ht]
    simp only [hcov]
    exact ⟨hc.aestronglyMeasurable,(B.gradSize_slice hf ht).trans_lt h₂⟩
  obtain ⟨v,hv,-⟩ := (ProductSlab.leaf_classes (G := fun x => B.g (t,x))
    (fun x => H.elliptic ⟨ht,mem_univ x⟩) (H.leaf_metricOn ht)).mpr ⟨hw,h₆',h₂'⟩
  exact ⟨v,hv⟩

/-- Compact smooth tests are dense for the gradient size. -/
theorem energy_approx (hE : EnergySlice t f) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ φ : Test ℝ,
    B.leafSize t 2 (B.ds fun z => f z - φ z.2) < ε := by
  obtain ⟨v,hv⟩ := hE
  obtain ⟨_,⟨φ,rfl⟩,hφ⟩ := EMetric.mem_closure_iff.mp
    (dense_toCompletion (M := H.leafAt ht) (F := ℝ) ((H.leafSpace ht).symm v)) ε hε
  refine ⟨φ,?_⟩
  have h : ScalarEnergy.value (H.leafSpace ht ((H.leafSpace ht).symm v -
      toCompletion ℝ (H.leafAt ht) φ)) =ᵐ[volume] fun x : ChartSpace => f (t,x) - φ x := by
    rw [map_sub,map_sub,LinearEquiv.apply_symm_apply]
    filter_upwards [Lp.coeFn_sub (ScalarEnergy.value v)
      (ScalarEnergy.value (H.leafSpace ht (toCompletion ℝ (H.leafAt ht) φ))),hv,
        (H.leafSpace_test ht φ).1] with x h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
  rw [← energy_gradient_size H (hf.sub (test_slab s φ)) ht h,H.leafSpace_size ht,
    ← edist_eq_enorm_sub]
  exact hφ

end Framed

end Curvature.Optical.Lapse
