import Curvature.Weighted.WeakCalculus.Product
import Curvature.Analysis.Partition

/-!
# Testing one weak equation on an open cover

Lemma 16.11 (`st:fd016-1:weak-locality`). The finite partition is
chosen for the support of the given test. The differential operators
act on its pieces before the pieces are summed.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Manifold
noncomputable section

namespace Curvature.Weighted.Locality

open Sobolev (HasWeakDeriv testD testD_cons integrable_test_smul)

variable {E : Type*} [NormedAddCommGroup E] {Ω : Region} {f g : X → E}
    {ι : Type*} (U : ι → Region) (hc : (Ω : Set X) ⊆ ⋃ i, (U i : Set X))

include hc in
theorem local_integrable (h : ∀ i, LocallyIntegrableOn f (U i : Set X)) :
    LocallyIntegrableOn f (Ω : Set X) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
  have he := h i x hi
  rw [nhdsWithin_eq_nhds.mpr ((U i).isOpen.mem_nhds hi)] at he
  exact he.filter_mono nhdsWithin_le_nhds

include hc in
theorem local_two (h : ∀ i, LocalL2 (U i) f) : LocalL2 Ω f := by
  rw [LocalL2.iff_square]
  refine ⟨(local_integrable U hc (fun i => (h i).locallyIntegrable)).aestronglyMeasurable,?_⟩
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mp
  exact local_integrable U hc fun i =>
    (locallyIntegrableOn_iff (U i).isOpen.isLocallyClosed).mpr
      ((LocalL2.iff_square _ _).mp (h i)).2

theorem derivative_sum {n : ℕ} {V : Fin n → Region}
    (φ : 𝓓(Ω,ℝ)) (ψ : ∀ i, 𝓓(V i,ℝ))
    (he : ⇑φ = fun x => ∑ i, ψ i x) (vs : List X) :
    ⇑(testD vs φ) = fun x => ∑ i, testD vs (ψ i) x := by
  induction vs with
  | nil => exact he
  | cons v vs ih =>
    funext x
    have hh (i : Fin n) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (testD vs (ψ i)) x :=
      (testD vs (ψ i)).contDiff.differentiable (by simp) x
    rw [testD_cons,ih,fderiv_fun_sum hh,sum_apply]
    simp only [testD_cons]

variable [NormedSpace ℝ E]

include hc in
theorem weak (vs : List X) (h : ∀ i, HasWeakDeriv volume (U i) vs f g) :
    HasWeakDeriv volume Ω vs f g := by
  have hf := local_integrable U hc fun i => (h i).source
  have hg := local_integrable U hc fun i => (h i).target
  refine ⟨hf,hg,fun φ => ?_⟩
  obtain ⟨n,k,ρ,_,_,hs,_,W,_,hw,hr⟩ := finite_smooth_partition 𝓘(ℝ,X)
    φ.hasCompactSupport (fun i => (U i : Set X)) (fun i => (U i).isOpen)
    (φ.tsupport_subset.trans hc)
  let ψ : ∀ i, 𝓓(U (k i),ℝ) := fun i =>
    ⟨fun x => ρ i x * φ x, (ρ i).contMDiff.contDiff.mul φ.contDiff,
      φ.hasCompactSupport.mul_left,tsupport_mul_subset_left.trans (hs i).2⟩
  have he : ⇑φ = fun x => ∑ i, ψ i x := by
    funext x
    change φ x = ∑ i, ρ i x * φ x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [hr x (hw hx),one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have hd := derivative_sum φ ψ he vs
  have hs₁ (x : X) : φ x • g x = ∑ i, ψ i x • g x := by
    rw [congrFun he x,Finset.sum_smul]
  have hs₂ (x : X) : testD vs φ x • f x = ∑ i, testD vs (ψ i) x • f x := by
    rw [congrFun hd x,Finset.sum_smul]
  simp_rw [hs₁,hs₂]
  rw [integral_finsetSum _ (fun i _ => integrable_test_smul (h (k i)).target (ψ i)),
    integral_finsetSum _ (fun i _ => integrable_test_smul (h (k i)).source (testD vs (ψ i))),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (h (k i)).equation (ψ i)

end Curvature.Weighted.Locality
