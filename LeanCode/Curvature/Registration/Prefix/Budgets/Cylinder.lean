import Curvature.Registration.Prefix.Budgets.Majorants
import Curvature.Registration.Prefix.Budgets.NormalVolume
import Curvature.SpatialCap.MeasurableCuts

/-!
# Whole-cylinder mixed norms in normal labels

For `st:fd195-2:budgets` and `jet:setting`, use the original clock
and induced measure, with the original ordered frame derivatives.
Weak L³ is compared via the strict superlevel distributions. In
particular, making the cylinder smaller never increases a norm.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Harmonic (X)
open Temporal (Model)
open Curvature.Terminal

namespace Prefix

def errorDerivative (R : UnitSlab true) {p : ℕ} (l : Word p) (β : Slot) (k : Spatial) :=
  Connection.matrix (Connection.D (𝓡∂ 4) (R.C.e β)) (Orders.error R p (l,k))

end Prefix

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι]

def localVolume (t : ℝ) :=
  (I.coord.μ t).restrict (ball (0:X) F.R₂)

def cylinderSize (U : ι → I.cap.R.M → Mat) (q : ℝ≥0∞) :=
  eLpNorm (fun t => eLpNorm (fun x => I.labelLength U (t,x)) q (I.localVolume t)) ⊤
    (volume.restrict SpatialCap.times)

def cylinderWeak (U : ι → I.cap.R.M → Mat) :=
  eLpNorm (fun t => Lorentz.weak (I.localVolume t) (fun x => I.labelLength U (t,x)) 3) ⊤
    (volume.restrict SpatialCap.times)

theorem cylinder_measurable (U : ι → I.cap.R.M → Mat)
    (hU : Continuous (I.cap.R.arrayLength U)) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    Measurable (fun t : SpatialCap.times =>
      eLpNorm (fun x => I.labelLength U (t.val,x)) q (I.localVolume t.val)) ∧
    Measurable (fun t : SpatialCap.times =>
      Lorentz.weak (I.localVolume t.val) (fun x => I.labelLength U (t.val,x)) 3) := by
  let p := I.G.capParameters I.size
  have hh : ContinuousOn (I.labelLength U) p.K :=
    hU.comp_continuousOn (I.cap.R.Y_smooth.continuousOn.mono p.subset)
  have he := (Family.region I.cap.B I.G I.size).measurable_cuts hh.restrict.measurable hq
  exact ⟨he.1,he.2.1⟩

theorem cylinder_le (U : ι → I.cap.R.M → Mat) (q : ℝ≥0∞) {C : ℝ≥0∞}
    (h : ∀ t : I.cap.R.J, I.cap.R.arraySize U t q ≤ C) :
    I.cylinderSize U q ≤ C := by
  unfold cylinderSize
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet SpatialCap.times from measurableSet_Icc)]
    with t ht
  rw [enorm_eq_self]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((I.label_norm U ⟨t,ht⟩ q).trans_le (h _))

local instance leafCountable (R : UnitSlab true) (t : R.J) :
    SecondCountableTopology (R.Slice t) := Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem weak_label (U : ι → I.cap.R.M → Mat) (t : I.cap.R.J) :
    Lorentz.weak (I.localVolume t.val) (fun x => I.labelLength U (t.val,x)) 3 ≤
      Cartan.Mixed.Size.weakThree.eval (I.cap.R.cartan.slab.slice
        (EuclideanSpace.basisFun (Fin 3) ℝ) t.val)
          (fun p => (I.cap.R.arrayLength U p).toNNReal) := by
  let R := I.cap.R
  let f (p : R.M) := (R.arrayLength U p).toNNReal
  let μ := R.cartan.slab.slice (EuclideanSpace.basisFun (Fin 3) ℝ) t.val
  have hd : Lorentz.distribution (I.localVolume t.val)
      (fun x => I.labelLength U (t.val,x)) ≤ Lorentz.distribution μ f := by
    intro r
    have hm : MeasurableEmbedding (R.j t) := MeasurableEmbedding.subtype_coe
      (measurableSet_eq_fun R.slab.clock_smooth.continuous.measurable
        (measurable_const (a := t.val)))
    have he : MeasurableEmbedding (I.cap.B.R.label t) := (R.label t).toHomeomorph.measurableEmbedding
    unfold μ Lorentz.distribution
    rw [R.cartan.slab.slice_eq _ t]
    change _ ≤ ((R.μ t).map (R.j t)) _
    rw [hm.map_apply,← Family.coordMeasure I.cap.B I.G I.size t,he.map_apply]
    apply (Measure.restrict_le_self _).trans
    apply measure_mono
    intro x hx
    have hn : 0 ≤ I.labelLength U (t.val,x) := Real.sqrt_nonneg _
    change r < ‖I.labelLength U (t.val,x)‖ at hx
    change r < ((I.labelLength U (t.val,x)).toNNReal : ℝ)
    simpa [Real.norm_of_nonneg hn,Real.coe_toNNReal _ hn] using hx
  exact iSup_mono fun r => iSup_mono fun _ =>
    mul_le_mul_right (Lorentz.rearrangement_mono_of_distribution hd r) _

theorem weak_le (U : ι → I.cap.R.M → Mat) :
    I.cylinderWeak U ≤ I.cap.R.arrayMixed U ⊤ .weakThree := by
  unfold cylinderWeak UnitSlab.arrayMixed
  apply eLpNorm_mono_enorm_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet SpatialCap.times from measurableSet_Icc)]
    with t ht
  rw [enorm_eq_self,enorm_eq_self]
  exact I.weak_label U ⟨t,ht⟩

theorem Z_bound : I.cylinderWeak I.cap.R.Z ≤ ENNReal.ofReal (M * (F.C' * η)) := by
  refine (I.weak_le _).trans (le_trans (le_add_self.trans I.cap.B.bounds.mixed) ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left A.size.1.le F.C'_ge) (zero_le_one.trans A.comparison))

end Family.Base
end Curvature.Registration
