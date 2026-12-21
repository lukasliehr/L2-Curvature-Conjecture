import Curvature.Einstein.State.Basic
import Curvature.Analysis.MixedProduct.Open

/-!
# Calculus of bounded continuous paths

For `st:fd029-3:jet-products`, evaluation of a variable family of
bounded linear maps on a variable bounded vector field is itself
a bounded bilinear map in supremum norm.
-/

open Filter MeasureTheory Module Set
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

private def pointApply (A : Domain →ᵇ V →L[ℝ] W) (u : Domain →ᵇ V) : Domain →ᵇ W :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => A x (u x))
    (A.continuous.clm_apply u.continuous) (‖A‖ * ‖u‖) fun x =>
      ((A x).le_opNorm (u x)).trans (mul_le_mul (A.norm_coe_le_norm x) (u.norm_coe_le_norm x)
        (norm_nonneg (u x)) (norm_nonneg A))

def applyBC (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (Domain →ᵇ V →L[ℝ] W) →L[ℝ] (Domain →ᵇ V) →L[ℝ] (Domain →ᵇ W) := by
  let L : (Domain →ᵇ V →L[ℝ] W) →ₗ[ℝ] (Domain →ᵇ V) →ₗ[ℝ] Domain →ᵇ W :=
    { toFun := fun A =>
        { toFun := pointApply A
          map_add' := fun u v => by ext; simp [pointApply]
          map_smul' := fun c u => by ext; simp [pointApply] }
      map_add' := fun A B => by ext; simp [pointApply]
      map_smul' := fun c A => by ext; simp [pointApply] }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := Domain →ᵇ V →L[ℝ] W) (F := Domain →ᵇ V) (G := Domain →ᵇ W) L 1 fun A u =>
      BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_
  intro x
  rw [one_mul]
  exact ((A x).le_opNorm (u x)).trans (mul_le_mul (A.norm_coe_le_norm x) (u.norm_coe_le_norm x)
    (norm_nonneg (u x)) (norm_nonneg A))

@[simp] theorem applyBC_apply (A : Domain →ᵇ V →L[ℝ] W) (u : Domain →ᵇ V) (x : Domain) :
    applyBC V W A u x = A x (u x) := rfl

variable {I : Set ℝ} {k : ℕ∞} {u v : Field V} {A : Field (V →L[ℝ] W)}

theorem BCPath.congr (hu : BCPath I k u) (he : ∀ t ∈ I, ∀ x, u t x = v t x) :
    BCPath I k v := by
  obtain ⟨f,hf,h⟩ := hu
  exact ⟨f,hf,fun t ht => (h t ht).trans (funext (he t ht))⟩

theorem BCPath.postcomp (hu : BCPath I k u) (T : V →L[ℝ] W) :
    BCPath I k (fun t x => T (u t x)) := by
  obtain ⟨f,hf,h⟩ := hu
  exact ⟨_,(T.compLeftContinuousBounded Domain).contDiff.comp_contDiffOn hf,
    fun t ht => funext fun x => congrArg T (congrFun (h t ht) x)⟩

theorem BCPath.clm_apply (hA : BCPath I k A) (hu : BCPath I k u) :
    BCPath I k (fun t x => A t x (u t x)) := by
  obtain ⟨F,hF,h⟩ := hA
  obtain ⟨f,hf,h'⟩ := hu
  refine ⟨_,((applyBC V W).contDiff.comp_contDiffOn hF).clm_apply hf,fun t ht => ?_⟩
  funext x
  change F t x (f t x) = _
  rw [h t ht,h' t ht]

theorem BCPath.smul (hu : BCPath I k u) (n : ℕ) :
    BCPath I k (fun t x => n • u t x) := by
  obtain ⟨f,hf,h⟩ := hu
  exact ⟨_,hf.const_smul n,fun t ht => funext fun x => congrArg (n • ·) (congrFun (h t ht) x)⟩

theorem BCPath.sum {ι : Type*} {f : ι → Field V} (s : Finset ι)
    (h : ∀ i ∈ s, BCPath I k (f i)) :
    BCPath I k (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  choose! w hw he using fun i hi => h i hi
  refine ⟨fun t => ∑ i ∈ s, w i t,ContDiffOn.sum hw,fun t ht => ?_⟩
  funext x
  rw [BoundedContinuousFunction.sum_apply]
  exact Finset.sum_congr rfl fun i hi => congrFun (he i hi t ht) x

theorem BoundedJets.value (hu : BoundedJets I k u) : BCPath I k u := by
  exact (hu.bounded 0).congr fun t _ x => by rw [jets,Mixed.derivs_zero]

end Curvature.Einstein.Iteration
