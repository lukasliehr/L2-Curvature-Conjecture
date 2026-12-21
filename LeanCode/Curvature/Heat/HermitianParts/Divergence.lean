import Curvature.Heat.HermitianParts.Current

/-!
# Divergence of the real current in an arbitrary orthonormal basis

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). A normal frame computes
the divergence at its center. Both diagonal sums are invariant under
orthonormal changes, so the resulting formula applies also to the
measurable bases used for the L² spaces.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology
noncomputable section

namespace Curvature.Heat.Hermitian.Parts
open Observer

private theorem slot_invariant {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {g : LinearMap.BilinForm ℝ V} {b : Basis ι ℝ V} {d : Basis κ ℝ V}
    (hb : OrthoFrame g b) (hd : OrthoFrame g d) (Z L : V →ₗ[ℝ] W) :
    (∑ i, ⟪Z (b i),L (b i)⟫_ℝ) = ∑ j, ⟪Z (d j),L (d j)⟫_ℝ :=
  Current.sum_diagonal hb hd (LinearMap.mk₂ ℝ (fun u v => ⟪Z u,L v⟫_ℝ)
    (by intros; simp [inner_add_left]) (by intros; simp [inner_smul_left])
    (by intros; simp [inner_add_right]) (by intros; simp [inner_smul_right]))

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℝ (P x)]
    [FiberBundle A P] [VectorBundle ℝ A P]
    {g : BilinearField 𝓘(ℝ,E) M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M} {U : Set M}
    (hg : IsRiemannian 𝓘(ℝ,E) g) (D : CovariantDerivative 𝓘(ℝ,E) A P)
    {X : ι → ∀ p : M, TangentSpace 𝓘(ℝ,E) p}
    {Z : ∀ p : M, TangentSpace 𝓘(ℝ,E) p →L[ℝ] P p}
local notation "I" => 𝓘(ℝ,E)

variable [ContMDiffVectorBundle ∞ A P 𝓘(ℝ,E)] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ A P]
    [FiniteDimensional ℝ A]
variable {s : ∀ p : M, P p}
    (hZ : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,E →L[ℝ] A)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] A) p (Z p)))
    (hs : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,A)) ∞
      (fun p => TotalSpace.mk' A p (s p)))

include hZ hs in
private theorem frame_divergence (hm : D.IsMetricCompatible)
    (ho : IsOpen U) (hx : x ∈ U) (hX : IsLocalFrameOn I E ∞ X U)
    (he : ∀ q ∈ U, ∀ i j, g q (X i q) (X j q) = if i = j then 1 else 0)
    (hn : ∀ i, hg.vectorDerivative (X i) x = 0) :
    hg.divergence (current hg s Z) x =
      (∑ i, ⟪Z x (X i x),D s x (X i x)⟫_ℝ) - ⟪adjoint hg D Z hZ x,s x⟫_ℝ := by
  let a (i : ι) (p : M) := ⟪Z p (X i p),s p⟫_ℝ
  have ha (i : ι) : MDifferentiableAt I 𝓘(ℝ,ℝ) (a i) x :=
    ((coefficient_smooth hZ hs (hX.contMDiffOn i)).contMDiffAt
      (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc : ∀ᶠ p in 𝓝 x, current hg s Z p = ∑ i, a i p • X i p :=
    eventually_of_mem (ho.mem_nhds hx) fun p hp => current_frame hg hX hp (he p hp)
  have ht := Current.trace_of_components hg.toSmoothMetric
    (fun i => (hX.contMDiffAt ho hx i).mdifferentiableAt (by simp))
    hn (hX.toBasisAt hx) (fun i => (hX.toBasisAt_coe hx i).symm) ha
  refine (Current.divergence_congr hg.toSmoothMetric hc).trans (ht.trans ?_)
  rw [adjoint_in_frame hg D hZ ho hx hX (he x hx)]
  simp only [hn,zero_apply,map_zero,sub_zero,inner_neg_left,sum_inner,sub_neg_eq_add,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]
  exact hm.mvfderiv_inner_eq (X i)
    (((eval_smooth hZ (hX.contMDiffOn i)).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt
      (by simp)) (hs.mdifferentiable (by simp) x)

include hZ hs in
theorem divergence (hm : D.IsMetricCompatible)
    {b : Basis ι ℝ (TangentSpace I x)} (hb : OrthoFrame (g x).toBilinForm b) :
    hg.divergence (current hg s Z) x =
      (∑ i, ⟪Z x (b i),D s x (b i)⟫_ℝ) - ⟪adjoint hg D Z hZ x,s x⟫_ℝ := by
  obtain ⟨U,X,ho,hx,hX,he,hn⟩ := hg.normal_frame x
  rw [frame_divergence hg D hZ hs hm ho hx hX he hn]
  have h := slot_invariant (frame_ortho hX hx (he x hx)) hb
    (Z x).toLinearMap (D s x).toLinearMap
  simp only [hX.toBasisAt_coe] at h
  exact congrArg (· - ⟪adjoint hg D Z hZ x,s x⟫_ℝ) h

end Curvature.Heat.Hermitian.Parts
