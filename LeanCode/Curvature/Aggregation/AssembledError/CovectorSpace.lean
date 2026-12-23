import Curvature.Aggregation.AssembledError.Cuts

/-!
# The space `L²(dV)` of complex covector fields

For `st:zp-s147:errors`. The measurable classes of complex covector fields on a cut with
`∫|Z|² dV < ∞`, for the observer length, form a normed space. A smooth orthonormal frame
`(T,E₁,E₂,E₃)` identifies it with `L²(dV;ℂ⁴)`, so it is complete. The norm does not depend on the
frame.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Space)
open Optical.AngularGeometry
open Optical.Buffer (SliceFrame)
open Optical.NormalData (Event)
open Optical.PhaseSlab (slabVolume)
open Optical.Slab (side)

variable {J : Time.Domain} (D : NormalSlab J Space Space) {s S : ℝ}

/-- A smooth orthonormal frame of the slices, obtained by Gram–Schmidt. -/
def sliceFrame : SliceFrame D := (FIO.Face.exists_sliceFrame D).some

/-- A function that is continuous on the slab is measurable on every cut. -/
theorem measurable_cut {F : Type*} [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F]
    [SecondCountableTopology F] {G : Event → F} (hG : ContinuousOn G (side J.carrier Space)) :
    AEStronglyMeasurable G (cutVolume D s S) := by
  have h : AEStronglyMeasurable G ((slabVolume D).restrict (side J.carrier Space)) :=
    hG.aestronglyMeasurable (side_measurable J)
  have h₀ : (slabVolume D).restrict (side J.carrier Space) = slabVolume D :=
    Measure.restrict_eq_self_of_ae_mem ((slabVolume_mem D).mono fun _ hp => ⟨hp,mem_univ _⟩)
  rw [h₀] at h
  exact h.mono_measure Measure.restrict_le_self

section Entries

variable (F : SliceFrame D) {Z : Event → Event →L[ℝ] ℂ} {W : Event → EuclideanSpace ℂ (Fin 4)}

theorem entries_measurable (hZ : AEStronglyMeasurable Z (cutVolume D s S)) :
    AEStronglyMeasurable (fun p => entries F p (Z p)) (cutVolume D s S) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℂ).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun a => AEStronglyMeasurable.aemeasurable ?_).aestronglyMeasurable
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hZ.prodMk (measurable_cut D (vec_contDiff F a).continuousOn))

theorem expand_measurable (hW : AEStronglyMeasurable W (cutVolume D s S)) :
    AEStronglyMeasurable (fun p => expand F p (W p)) (cutVolume D s S) := by
  have h : (fun p => expand F p (W p)) = ∑ a, fun p => W p a • coframe F p a :=
    funext fun p => by
      rw [Finset.sum_apply]
      rfl
  rw [h]
  refine Finset.aestronglyMeasurable_sum _ fun a _ => ?_
  have h₁ : AEStronglyMeasurable (fun p => W p a) (cutVolume D s S) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℂ) a).comp_aestronglyMeasurable hW
  exact h₁.smul (measurable_cut D (coframe_continuous F a))

/-- The entries of a covector field have the norm of the field. -/
theorem entries_covectorNorm (Z : Event → Event →L[ℝ] ℂ) :
    eLpNorm (fun p => entries F p (Z p)) 2 (cutVolume D s S) = covectorNorm D s S Z := by
  refine eLpNorm_congr_norm_ae ((cutVolume_mem D).mono fun p hp => ?_)
  rw [entries_norm F hp,Real.norm_of_nonneg (covLength_nonneg D p _)]

end Entries

variable (s S) in
/-- The measurable classes of complex covector fields on the cut with finite `L²(dV)` norm. -/
def covectorClasses : Submodule ℂ (Event →ₘ[cutVolume D s S] (Event →L[ℝ] ℂ)) where
  carrier := {Z | covectorNorm D s S Z < ⊤}
  zero_mem' := by
    have h := covectorNorm_congr D (AEEqFun.coeFn_zero (μ := cutVolume D s S) (α := Event)
      (β := Event →L[ℝ] ℂ))
    have h₀ : covectorNorm D s S (0 : Event → Event →L[ℝ] ℂ) = 0 := by
      have h₁ : (fun p => covLength D p ((0 : Event → Event →L[ℝ] ℂ) p)) = 0 :=
        funext fun p => (covLength_eq_zero D p 0).mpr rfl
      rw [covectorNorm,h₁,eLpNorm_zero]
    change covectorNorm D s S (0 : Event →ₘ[cutVolume D s S] (Event →L[ℝ] ℂ)) < ⊤
    rw [h,h₀]
    exact ENNReal.zero_lt_top
  add_mem' {Z W} hZ hW := by
    change covectorNorm D s S (Z + W : Event →ₘ[cutVolume D s S] (Event →L[ℝ] ℂ)) < ⊤
    rw [covectorNorm_congr D (AEEqFun.coeFn_add Z W),
      ← entries_covectorNorm D (sliceFrame D)]
    have h : (fun p => entries (sliceFrame D) p ((Z + W : Event → Event →L[ℝ] ℂ) p)) =
        (fun p => entries (sliceFrame D) p (Z p)) + fun p => entries (sliceFrame D) p (W p) :=
      funext fun p => map_add (entries (sliceFrame D) p) _ _
    rw [h]
    refine (eLpNorm_add_le (entries_measurable D _ Z.aestronglyMeasurable)
      (entries_measurable D _ W.aestronglyMeasurable) one_le_two).trans_lt ?_
    rw [entries_covectorNorm,entries_covectorNorm]
    exact ENNReal.add_lt_top.mpr ⟨hZ,hW⟩
  smul_mem' a Z hZ := by
    change covectorNorm D s S (a • Z : Event →ₘ[cutVolume D s S] (Event →L[ℝ] ℂ)) < ⊤
    rw [covectorNorm_congr D (AEEqFun.coeFn_smul a Z)]
    exact (covectorNorm_smul D a _).trans_lt (ENNReal.mul_lt_top enorm_lt_top hZ)

variable (s S) in
/-- The space `L²(dV)` of complex covector fields on the cut `[s,S]`. -/
def CovectorL2 : Type := covectorClasses D s S

namespace CovectorL2

variable {D}

instance : AddCommGroup (CovectorL2 D s S) := inferInstanceAs (AddCommGroup (covectorClasses D s S))
instance : Module ℂ (CovectorL2 D s S) := inferInstanceAs (Module ℂ (covectorClasses D s S))

/-- A representative of a class. -/
def field (Z : CovectorL2 D s S) : Event → Event →L[ℝ] ℂ :=
  (Subtype.val (p := (· ∈ covectorClasses D s S)) Z : Event →ₘ[cutVolume D s S] (Event →L[ℝ] ℂ))

theorem field_measurable (Z : CovectorL2 D s S) :
    AEStronglyMeasurable Z.field (cutVolume D s S) :=
  (Subtype.val (p := (· ∈ covectorClasses D s S)) Z).aestronglyMeasurable

theorem field_finite (Z : CovectorL2 D s S) : covectorNorm D s S Z.field < ⊤ :=
  Subtype.property (p := (· ∈ covectorClasses D s S)) Z

theorem ext {Z W : CovectorL2 D s S} (h : Z.field =ᵐ[cutVolume D s S] W.field) : Z = W :=
  Subtype.ext (AEEqFun.ext h)

theorem field_add (Z W : CovectorL2 D s S) :
    (Z + W).field =ᵐ[cutVolume D s S] fun p => Z.field p + W.field p := AEEqFun.coeFn_add _ _

theorem field_smul (a : ℂ) (Z : CovectorL2 D s S) :
    (a • Z).field =ᵐ[cutVolume D s S] fun p => a • Z.field p := AEEqFun.coeFn_smul _ _

/-- The class of a measurable covector field with finite norm. -/
def mk (Z : Event → Event →L[ℝ] ℂ) (hZ : AEStronglyMeasurable Z (cutVolume D s S))
    (hf : covectorNorm D s S Z < ⊤) : CovectorL2 D s S :=
  ⟨AEEqFun.mk Z hZ,by
    change covectorNorm D s S (AEEqFun.mk Z hZ) < ⊤
    rwa [covectorNorm_congr D (AEEqFun.coeFn_mk Z hZ)]⟩

theorem field_mk (Z : Event → Event →L[ℝ] ℂ) (hZ : AEStronglyMeasurable Z (cutVolume D s S))
    (hf : covectorNorm D s S Z < ⊤) : (mk Z hZ hf).field =ᵐ[cutVolume D s S] Z :=
  AEEqFun.coeFn_mk Z hZ

section Frame

variable (F : SliceFrame D)

theorem entries_memLp (Z : CovectorL2 D s S) :
    MemLp (fun p => entries F p (Z.field p)) 2 (cutVolume D s S) :=
  ⟨entries_measurable D F Z.field_measurable,
    (entries_covectorNorm D F Z.field).trans_lt Z.field_finite⟩

/-- The class with given square integrable entries. -/
def ofEntries (W : Lp (EuclideanSpace ℂ (Fin 4)) 2 (cutVolume D s S)) : CovectorL2 D s S :=
  mk (fun p => expand F p (W p)) (expand_measurable D F (Lp.aestronglyMeasurable W)) (by
    have h : covectorNorm D s S (fun p => expand F p (W p)) = eLpNorm W 2 (cutVolume D s S) :=
      eLpNorm_congr_norm_ae ((cutVolume_mem D).mono fun p hp => by
        rw [expand_length F hp,norm_norm])
    rw [h]
    exact Lp.eLpNorm_lt_top W)

/-- The frame identifies the covector fields with `L²(dV;ℂ⁴)`. -/
def toFrame : CovectorL2 D s S ≃ₗ[ℂ] Lp (EuclideanSpace ℂ (Fin 4)) 2 (cutVolume D s S) where
  toFun Z := (entries_memLp F Z).toLp _
  map_add' Z W := by
    refine Lp.ext ?_
    filter_upwards [(entries_memLp F (Z + W)).coeFn_toLp,(entries_memLp F Z).coeFn_toLp,
      (entries_memLp F W).coeFn_toLp,Lp.coeFn_add ((entries_memLp F Z).toLp _)
        ((entries_memLp F W).toLp _),field_add Z W] with p h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₃,h₅,map_add]
  map_smul' a Z := by
    refine Lp.ext ?_
    filter_upwards [(entries_memLp F (a • Z)).coeFn_toLp,(entries_memLp F Z).coeFn_toLp,
      Lp.coeFn_smul a ((entries_memLp F Z).toLp _),field_smul a Z] with p h₁ h₂ h₃ h₄
    rw [h₁,RingHom.id_apply,h₃,Pi.smul_apply,h₂,h₄,map_smul]
  invFun := ofEntries F
  left_inv Z := by
    refine ext ?_
    filter_upwards [field_mk (D := D) (s := s) (S := S) _ (expand_measurable D F
      (Lp.aestronglyMeasurable ((entries_memLp F Z).toLp _))) _,
      (entries_memLp F Z).coeFn_toLp,cutVolume_mem D] with p h₁ h₂ hp
    refine h₁.trans ?_
    rw [h₂,expand_entries F hp]
  right_inv W := by
    refine Lp.ext ?_
    filter_upwards [(entries_memLp F (ofEntries F W)).coeFn_toLp,
      field_mk (D := D) (s := s) (S := S) _ (expand_measurable D F
        (Lp.aestronglyMeasurable W)) _,cutVolume_mem D] with p h₁ h₂ hp
    rw [h₁]
    refine (congrArg (entries F p) h₂).trans ?_
    exact entries_expand F hp _

theorem toFrame_ae (Z : CovectorL2 D s S) :
    toFrame F Z =ᵐ[cutVolume D s S] fun p => entries F p (Z.field p) :=
  (entries_memLp F Z).coeFn_toLp

end Frame

instance : NormedAddCommGroup (CovectorL2 D s S) :=
  NormedAddCommGroup.induced _ _ (toFrame (sliceFrame D)) (toFrame (sliceFrame D)).injective

/-- The norm is the `L²(dV)` norm of the observer length. -/
theorem norm_eq (Z : CovectorL2 D s S) : ‖Z‖ = (covectorNorm D s S Z.field).toReal := by
  change ‖toFrame (sliceFrame D) Z‖ = _
  rw [Lp.norm_def,eLpNorm_congr_ae (toFrame_ae _ Z),entries_covectorNorm]

theorem enorm_eq (Z : CovectorL2 D s S) :
    ENNReal.ofReal ‖Z‖ = covectorNorm D s S Z.field := by
  rw [norm_eq,ENNReal.ofReal_toReal Z.field_finite.ne]

instance : NormedSpace ℂ (CovectorL2 D s S) where
  norm_smul_le a Z := by
    rw [norm_eq,norm_eq,covectorNorm_congr D (field_smul a Z),covectorNorm_smul,ENNReal.toReal_mul,
      toReal_enorm]

/-- Every smooth orthonormal frame gives an isometry with `L²(dV;ℂ⁴)`. -/
def frameIsometry (F : SliceFrame D) :
    CovectorL2 D s S ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (Fin 4)) 2 (cutVolume D s S) where
  toLinearEquiv := toFrame F
  norm_map' Z := by
    change ‖toFrame F Z‖ = ‖Z‖
    rw [Lp.norm_def,eLpNorm_congr_ae (toFrame_ae _ Z),entries_covectorNorm,norm_eq]

instance : CompleteSpace (CovectorL2 D s S) :=
  (frameIsometry (sliceFrame D)).toIsometryEquiv.completeSpace

end CovectorL2
end Curvature.Aggregation.AssembledError
