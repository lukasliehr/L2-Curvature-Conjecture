import Curvature.Geometry.LocalInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Completing the differential of a submersion

For `st:coarea:foliation-chart` project onto the kernel along any
complement. The new free coordinates are linear functions. Their joint
derivative is injective on the kernel of the prescribed rows.
-/

open Filter Module Set
open scoped ContDiff
noncomputable section

namespace Curvature.Coarea

variable {V N E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ N] [FiniteDimensional ℝ E]

theorem complete_differential (split : V ≃L[ℝ] N × E) {L : V →L[ℝ] N}
    (hL : Function.Surjective L) :
    ∃ B : V →L[ℝ] E, Function.Injective (L.prod B) := by
  let K := LinearMap.ker L.toLinearMap
  have he : finrank ℝ K = finrank ℝ E := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL,finrank_top,split.toLinearEquiv.finrank_eq,finrank_prod] at h
    exact Nat.add_left_cancel h
  obtain ⟨P,hP⟩ := K.exists_isCompl
  let A := LinearEquiv.ofFinrankEq K E he
  let B := A.toLinearMap.comp (K.projectionOnto P hP)
  refine ⟨B.toContinuousLinearMap,?_⟩
  apply (LinearMap.ker_eq_bot (f := L.toLinearMap.prod B)).mp
  refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
  have h₁ : v ∈ K := congrArg Prod.fst hv
  have h₂ : B v = 0 := congrArg Prod.snd hv
  have hh : A (⟨v,h₁⟩ : K) = 0 := by
    rw [← Submodule.projectionOnto_apply_left hP (⟨v,h₁⟩ : K)]
    exact h₂
  exact congrArg Subtype.val ((map_eq_zero_iff A A.injective).mp hh)

open scoped ContDiff in
theorem local_coordinates_of_le {k : ℕ∞ω} (hk : 1 ≤ k) (split : V ≃L[ℝ] N × E) {O : Set V} {p : V} {f : V → N}
    (ho : IsOpen O) (hp : p ∈ O) (hs : ContDiffOn ℝ k f O)
    (hd : Function.Surjective (fderiv ℝ f p)) :
    ∃ ψ : OpenPartialHomeomorph V V, p ∈ ψ.source ∧ ψ.source ⊆ O ∧
      ContDiffOn ℝ k ψ ψ.source ∧ ContDiffOn ℝ k ψ.symm ψ.target ∧
      ∀ x, (split (ψ x)).1 = f x := by
  obtain ⟨B,hB⟩ := complete_differential split hd
  let φ := fun x => split.symm (f x,B x)
  have hc : ContDiffOn ℝ k φ O :=
    split.symm.contDiff.comp_contDiffOn (hs.prodMk B.contDiff.contDiffOn)
  have hi : Function.Injective (fderiv ℝ φ p) := by
    have hd' := ((hs.contDiffAt (ho.mem_nhds hp)).differentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hk)).hasFDerivAt
    have H := split.symm.toContinuousLinearMap.hasFDerivAt.comp p
      (hd'.prodMk B.hasFDerivAt)
    change Function.Injective (fderiv ℝ (split.symm.toContinuousLinearMap ∘
      (fun x => (f x,B x))) p)
    rw [H.fderiv]
    exact split.symm.injective.comp hB
  obtain ⟨ψ,hψ,hp',hsub,h₁,h₂⟩ := smoothLocalInverse_of_injective ho hp hc hk hi
  refine ⟨ψ,hp',hsub,h₁,h₂,fun x => ?_⟩
  rw [hψ,show φ x = _ from rfl,ContinuousLinearEquiv.apply_symm_apply]

theorem local_coordinates (split : V ≃L[ℝ] N × E) {O : Set V} {p : V} {f : V → N}
    (ho : IsOpen O) (hp : p ∈ O) (hs : ContDiffOn ℝ ∞ f O)
    (hd : Function.Surjective (fderiv ℝ f p)) :
    ∃ ψ : OpenPartialHomeomorph V V, p ∈ ψ.source ∧ ψ.source ⊆ O ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ x, (split (ψ x)).1 = f x :=
  local_coordinates_of_le (by simp) split ho hp hs hd

theorem independent_surjective {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {k : ℕ} (L : V →L[ℝ] EuclideanSpace ℝ (Fin k))
    {D : Fin k → V →L[ℝ] ℝ} (hd : ∀ i x, L x i = D i x) (hi : LinearIndependent ℝ D) :
    Function.Surjective L := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  apply (LinearMap.dualMap_injective_iff (f := L.toLinearMap)).mp
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun ℓ hℓ => ?_
  have hzero : (∑ i, ℓ (b i) • D i) = 0 := by
    ext x
    have he : ℓ (L x) = 0 := DFunLike.congr_fun hℓ x
    conv_lhs => rw [sum_apply]
    have hb (v : EuclideanSpace ℝ (Fin k)) (i) : b.repr v i = v i := by simp [b]
    simpa only [smul_apply, smul_eq_mul, ← hd, hb, map_smul, map_sum, mul_comm, he,
      zero_apply] using (congrArg ℓ (b.sum_repr (L x)))
  exact b.ext (Fintype.linearIndependent_iff.mp hi _ hzero)

end Curvature.Coarea
