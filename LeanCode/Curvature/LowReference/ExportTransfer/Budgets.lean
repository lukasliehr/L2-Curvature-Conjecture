import Curvature.LowReference.ExportTransfer.Arrays
import Curvature.LowReference.ExportTransfer.Bounds
import Curvature.Recovery.Budgets.CapDomains
import Curvature.Recovery.Datum.TimeRemainder

/-!
# The budgets of a unit slab from the bounds on its leaves

For `st:fd180-7:cartan`. The sum of slice norms, the norm of the derivative of `A - curl B`, the
mixed budget and the displayed sum with the suprema over all times are bounded by the bounds (LB1)
and by the norms of `A₀`, of `A - curl B` and of the remainder on the leaves. The normalization on
compact tests gives the equation at every point and the two integrability classes.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitSlab

open Cartan.Remainder (remainderArray weakSlice)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X)
open LowReference.ExportTransfer (remainderArray_smooth)
open Recovery
open SliceMeasurable (timeMeasure)
open UnitTime (domain)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

attribute [local instance] carrier_nonempty

universe u

variable {terminal : Bool} (R : UnitSlab.{u} terminal)

/-! ### The arrays of the fields -/

theorem field_error : matrices R.E₀ = curlError R.C R.potential.B := matrices_error R.C R.potential

theorem size_temporal (s : R.J) (q : ℝ≥0∞) : R.arraySize (R.d R.A₀) s q =
    R.framedSlab.leaves.slice q (grad R.C (temporalField R.C)) s :=
  (R.size_slice _ s q).trans (R.slice_congr (R.length_d R.A₀) q s)

/-- The mixed norms of `A₀`, of its normal derivative and of `A - curl B`. -/
theorem mixed_fields (q p : ℝ≥0∞) :
    R.arrayMixed R.A₀ q (.lp p) = R.framedSlab.leaves.mixed q p (temporalField R.C) ∧
    R.arrayMixed (R.dt R.A₀) q (.lp p) =
      R.framedSlab.leaves.mixed q p (time R.C (temporalField R.C)) ∧
    R.arrayMixed (R.potential.error R.C) q (.lp p) =
      R.framedSlab.leaves.mixed q p (curlError R.C R.potential.B) := by
  have h₀ : SmoothArray A₄ (temporalField R.C) := (fields_smooth R.C).2.1
  have h₁ : SmoothArray A₄ (time R.C (temporalField R.C)) := fun a =>
    (h₀ a).directional (R.C.smooth 0)
  have h₂ : SmoothArray A₄ (curlError R.C R.potential.B) := by
    rw [← matrices_error]
    exact fun a => R.potential.smooth_error R.C a.1 a.2.1 a.2.2
  refine ⟨R.mixed_slice R.A₀ h₀.continuous q p,R.mixed_slice (R.dt R.A₀) h₁.continuous q p,?_⟩
  rw [← matrices_error] at h₂ ⊢
  exact R.mixed_slice (R.potential.error R.C) h₂.continuous q p

/-- The weak norm of the remainder is a Borel function of time. -/
theorem weak_measurable : Measurable R.weakRemainder := by
  rw [show R.weakRemainder = weakSlice R.framedSlab.leaves (remainderArray R.potential R.C) from
    funext R.weak_slice]
  exact LowReference.ExportTransfer.weakSlice_measurable R.framedSlab
    (remainderArray_smooth R.potential R.C)

/-- The norm of the remainder in `L^∞` of time is at most the supremum over all times. -/
theorem mixed_weak : R.arrayMixed R.Z ⊤ .weakThree ≤ ⨆ s : R.J, R.weakRemainder s := by
  have hZ : Continuous (matrices R.Z) := by
    refine continuous_pi fun a => ?_
    have h := (remainderArray_smooth R.potential R.C a).mdifferentiable.continuous
    have h₁ := (continuous_const (y := Connection.sign a.2.1)).mul h
    refine h₁.congr fun p => ?_
    change Connection.sign a.2.1 * (Connection.sign a.2.1 * _) = _
    rw [← mul_assoc,Connection.sign_mul,one_mul]
    rfl
  rw [R.mixed_sizes R.Z hZ,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  refine essSup_le_of_ae_le _ (.of_forall fun s => ?_)
  refine le_trans (le_of_eq ((enorm_eq_self _).trans ?_)) (le_iSup R.weakRemainder s)
  rw [weakRemainder]
  refine congrArg (fun f : R.Slice s → NNReal => Cartan.Mixed.Size.weakThree.eval (R.μ s) f)
    (funext fun x => ?_)
  rw [R.length_matrices]
  rfl

/-- The norm of `d(A - curl B)` in `L^∞(L² ∩ L³)` is at most the supremum over all times. -/
theorem errorDerivative_sup : R.errorDerivative ≤
    ⨆ s : R.J, R.framedSlab.leaves.meet (grad R.C (curlError R.C R.potential.B)) [2,3] s := by
  have hE : SmoothArray A₄ (matrices R.E₀) := fun a => R.potential.smooth_error R.C a.1 a.2.1 a.2.2
  have hm : Measurable fun p => (R.arrayLength (R.d R.E₀) p).toNNReal := by
    simp only [length_matrices,length_d]
    exact (measurable_length (hE.grad (C := R.C)).measurable).real_toNNReal
  have hJ : MeasurableSet (domain terminal).carrier := (domain terminal).connected.measurableSet
  have hs (s : R.J) (p : ℝ≥0∞) : eLpNorm (R.arrayLength (R.d R.E₀)) p (R.cartan.slab.slice b₃ s) =
      R.framedSlab.leaves.slice p (grad R.C (curlError R.C R.potential.B)) s := by
    have h := R.cartan.slab.intrinsic_size b₃ (.lp p) hm s
    have h₀ (y : R.M) : ((R.arrayLength (R.d R.E₀) y).toNNReal : ℝ) =
        R.arrayLength (R.d R.E₀) y := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
    change eLpNorm (fun y => ((R.arrayLength (R.d R.E₀) y).toNNReal : ℝ)) p _ =
      eLpNorm (fun x => ((R.arrayLength (R.d R.E₀) (R.j s x)).toNNReal : ℝ)) p _ at h
    simp only [h₀] at h
    refine h.trans ((R.size_slice (R.d R.E₀) s p).trans ?_)
    rw [← R.field_error]
    exact R.slice_congr (R.length_d R.E₀) p s
  rw [errorDerivative,← map_comap_subtype_coe hJ,
    (MeasurableEmbedding.subtype_coe hJ).eLpNorm_map_measure,eLpNorm_exponent_top,
    eLpNormEssSup_eq_essSup_enorm]
  refine essSup_le_of_ae_le _ (.of_forall fun s => ?_)
  refine le_trans (le_of_eq ((enorm_eq_self _).trans ?_)) (le_iSup _ s)
  simp only [Function.comp_apply,hs,Leaves.meet,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero]

/-! ### The sum of the slice norms -/

/-- The slice budget without the Ricci tensor is bounded by (LB1) and the norm of `dA₀`. -/
theorem slice_budget {K η : ℝ} (H : R.framedSlab.LeafBounds R.potential K η) (s : R.J) :
    R.sliceBudget s ≤ ENNReal.ofReal (K * η) + ENNReal.ofReal (K * η) + ENNReal.ofReal (K * η) +
      R.framedSlab.leaves.slice 2 (grad R.C (temporalField R.C)) s + R.ricciSize s := by
  have h₁ := H.connection s
  have h₂ := H.energy s
  have h₃ := H.temporal s
  have e₁ : R.arraySize (R.d R.C.spatialA) s 2 =
      R.framedSlab.leaves.slice 2 (grad R.C (spatialField R.C)) s :=
    (R.size_slice _ s 2).trans (R.slice_congr (R.length_d R.C.spatialA) 2 s)
  have e₂ : R.arraySize (R.d (R.d R.potential.B)) s 2 =
      R.framedSlab.leaves.slice 2 (jet R.C 2 (matrices R.potential.B)) s :=
    (R.size_slice _ s 2).trans (R.slice_congr (R.length_dd R.potential.B) 2 s)
  have e₃ : R.arraySize (R.d (R.dt R.potential.B)) s 2 =
      R.framedSlab.leaves.slice 2 (grad R.C (time R.C (matrices R.potential.B))) s :=
    (R.size_slice _ s 2).trans (R.slice_congr (R.length_d (R.dt R.potential.B)) 2 s)
  have e₄ (q : ℝ≥0∞) : R.arraySize (R.d R.potential.B) s q =
      R.framedSlab.leaves.slice q (grad R.C (matrices R.potential.B)) s :=
    (R.size_slice _ s q).trans (R.slice_congr (R.length_d R.potential.B) q s)
  have e₅ : R.arraySize (R.dt R.C.spatialA) s 2 =
      R.framedSlab.leaves.slice 2 (time R.C (spatialField R.C)) s := R.size_slice _ s 2
  have e₆ : R.arraySize (R.dt R.potential.B) s 6 =
      R.framedSlab.leaves.slice 6 (time R.C (matrices R.potential.B)) s := R.size_slice _ s 6
  have e₇ (q : ℝ≥0∞) : R.arraySize R.C.spatialA s q =
      R.framedSlab.leaves.slice q (spatialField R.C) s := R.size_slice _ s q
  have e₈ (q : ℝ≥0∞) : R.arraySize R.C.A s q =
      R.framedSlab.leaves.slice q (connectionField R.C) s := R.size_slice _ s q
  simp only [Leaves.meet,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    at h₁ h₂
  simp only [sliceBudget,intersection,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,size_temporal,size_log,size_second,
    size_curvature]
  refine le_trans (le_of_eq ?_) (add_le_add_left (add_le_add_left (add_le_add (add_le_add h₁ h₂) h₃)
    (R.framedSlab.leaves.slice 2 (grad R.C (temporalField R.C)) s)) (R.ricciSize s))
  ring

/-! ### The potential equation -/

/-- The normalization on compact tests gives the equation at every point of every leaf, the caps
included, with `B ∈ L⁶` and `dB ∈ L²`. -/
theorem normalized_equation (H : R.framedSlab.Normalized R.potential) :
    R.potentialEquation ∧ R.inEnergy := by
  have h := R.framedSlab.normalized_iff.mp H
  refine ⟨fun s x i α β => ?_,fun s => ⟨?_,?_⟩⟩
  · rw [← R.C.lap_leaf (R.cartan.level s) (R.potential.smooth i α β) x]
    exact (h i α β s).2.2 x
  · have h₁ : MemLp (fun x : R.Slice s => arrayNorm (matrices R.potential.B x.val)) 6 (R.μ s) :=
      memLp_arrayNorm (by norm_num) fun a => (h a.1 a.2.1 a.2.2 s).1
    rwa [show R.arrayLength R.potential.B ∘ R.j s = fun x : R.Slice s =>
      arrayNorm (matrices R.potential.B x.val) from funext fun x => R.length_matrices _ x.val]
  · have hB : SmoothArray A₄ (matrices R.potential.B) := fun a =>
      R.potential.smooth a.1 a.2.1 a.2.2
    have h₂ (a : Fin 3 × Fin 4 × Fin 4) : MemLp (fun x : R.Slice s =>
        arrayNorm (grad R.C (single fun p => matrices R.potential.B p a) x.val)) 2 (R.μ s) := by
      rw [show (fun x : R.Slice s => arrayNorm (grad R.C (single fun p =>
          matrices R.potential.B p a) x.val)) = Green.covectorLength (R.γ s) (mvfderiv S₃
            fun x : R.Slice s => R.potential.B a.1 x.val a.2.1 a.2.2) from
        funext fun x => (length_restrict R.C (R.framedSlab.level s) (hB a) x).symm]
      exact (h a.1 a.2.1 a.2.2 s).2.1
    have h₃ : MemLp (fun x : R.Slice s => arrayNorm (grad R.C (matrices R.potential.B) x.val)) 2
        (R.μ s) := by
      refine memLp_arrayNorm (by norm_num) fun a => ?_
      refine (h₂ a.2).mono' ?_ (.of_forall fun x => ?_)
      · exact ((R.framedSlab.leaf_smooth ((hB.grad (C := R.C)) a) s).continuous
          ).aestronglyMeasurable
      · exact entry_length (grad R.C (single fun p =>
          matrices R.potential.B p a.2) x.val) (a.1,())
    rwa [show R.arrayLength (R.d R.potential.B) ∘ R.j s = fun x : R.Slice s =>
      arrayNorm (grad R.C (matrices R.potential.B) x.val) from
        funext fun x => (R.length_matrices _ x.val).trans (R.length_d _ x.val)]

end Curvature.Registration.UnitSlab
