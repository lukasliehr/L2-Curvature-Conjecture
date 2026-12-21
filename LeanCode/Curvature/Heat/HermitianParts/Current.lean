import Curvature.Heat.HermitianParts.Adjoint
import Curvature.Measure.Divergence

/-!
# The real current for a bundle and a bundle-valued covector

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). Raising the scalar
one-form produces a vector field on the actual manifold. Its smooth
frame expression is independent of the frame on the full frame domain.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology
noncomputable section

namespace Curvature.Heat.Hermitian.Parts
open Observer

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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

/-- The metric dual of the real covector pairing. -/
def current (s : ∀ p : M, P p) (Z : ∀ p : M, TangentSpace I p →L[ℝ] P p)
    (x : M) : TangentSpace I x :=
  (hg.flat x).symm {
    toFun := fun v => ⟪Z x v,s x⟫_ℝ
    map_add' := fun u v => by rw [map_add,inner_add_left]
    map_smul' := fun a v => by rw [map_smul,real_inner_smul_left]; rfl }

variable {s : ∀ p : M, P p}

omit [VectorBundle ℝ A P] in
theorem current_basis {b : Basis ι ℝ (TangentSpace I x)}
    (hb : OrthoFrame (g x).toBilinForm b) :
    current hg s Z x = ∑ i, ⟪Z x (b i),s x⟫_ℝ • b i := by
  apply (hg.flat x).injective
  apply b.ext
  intro i
  rw [current,LinearEquiv.apply_symm_apply,hg.flat_apply]
  change ⟪Z x (b i),s x⟫_ℝ = (g x).toBilinForm _ _
  rw [hb.coord]
  simp [map_sum,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem current_frame (hX : IsLocalFrameOn I E ∞ X U)
    (hx : x ∈ U) (he : ∀ i j, g x (X i x) (X j x) = if i = j then 1 else 0) :
    current hg s Z x = ∑ i, ⟪Z x (X i x),s x⟫_ℝ • X i x := by
  rw [current_basis hg (frame_ortho hX hx he)]
  simp only [hX.toBasisAt_coe]

theorem current_supported (hk : Supported s ∨ Supported Z) : Supported (current hg s Z) := by
  rcases hk with ⟨K,hK,h⟩|⟨K,hK,h⟩
  · refine ⟨K,hK,fun p hp => ?_⟩
    rw [current_basis hg (hg.exists_ortho p).choose_spec,h p hp]
    simp
  · refine ⟨K,hK,fun p hp => ?_⟩
    rw [current_basis hg (hg.exists_ortho p).choose_spec,h p hp]
    simp

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ A P]
variable (hZ : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,E →L[ℝ] A)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] A) p (Z p)))
    (hs : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,A)) ∞
      (fun p => TotalSpace.mk' A p (s p)))

include hZ hs in
omit [FiniteDimensional ℝ E] in
theorem coefficient_smooth {Y : ∀ p : M, TangentSpace I p} (hY : SmoothOn Y U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun p => ⟪Z p (Y p),s p⟫_ℝ) U :=
  ContMDiffOn.inner_bundle (b := id) (v := fun p => Z p (Y p)) (w := s)
    (eval_smooth hZ hY) hs.contMDiffOn

include hZ hs in
theorem current_smooth : ContMDiff I (I).tangent ∞ (T% (current hg s Z)) := by
  intro x
  obtain ⟨U,X,ho,hx,hX,he,_⟩ := hg.normal_frame x
  let r (i : Fin (finrank ℝ E)) (p : M) := ⟪Z p (X i p),s p⟫_ℝ • X i p
  have hr (i) : SmoothOn (r i) U :=
    (coefficient_smooth hZ hs (hX.contMDiffOn i)).smul_section (hX.contMDiffOn i)
  have H := ContMDiffOn.sum_section (s := Finset.univ) (t := r) (fun i _ => hr i)
  apply (H.contMDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' E y) (current_frame hg hX hy (he y hy))

end Curvature.Heat.Hermitian.Parts
