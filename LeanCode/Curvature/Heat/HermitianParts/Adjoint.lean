import Curvature.Heat.HermitianParts.Connection
import Curvature.Geometry.Current.Invariant
import Curvature.Geometry.OpenConnection

/-!
# Negative trace of the induced covariant derivative

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). The two inputs of
the derivative are tangent vectors. Its trace is independent of the
chosen orthonormal frame. It is smooth, and preserves compact support.
The arguments work on the underlying real bundle.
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

/-- The formal adjoint is minus the trace over the two ordered tangent
slots. The induced differential includes the Levi-Civita connection
on the slot already present in the input. -/
def adjoint (Z : ∀ p : M, TangentSpace I p →L[ℝ] P p)
    (hZ : ContMDiff I ((I).prod 𝓘(ℝ,E →L[ℝ] A)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] A) p (Z p))) (x : M) : P x :=
  let b := (hg.exists_ortho x).choose;
  -∑ i, Current.baseDifferential hg.toSmoothMetric D Z
    (hZ.mdifferentiable (by simp) x) (b i) (b i)

variable (hZ : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,E →L[ℝ] A)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] A) p (Z p)))

include hZ

theorem adjoint_eq_trace {b : Basis ι ℝ (TangentSpace I x)}
    (hb : OrthoFrame (g x).toBilinForm b) :
    adjoint hg D Z hZ x =
      -∑ i, Current.baseDifferential hg.toSmoothMetric D Z
        (hZ.mdifferentiable (by simp) x) (b i) (b i) :=
  congrArg Neg.neg (Current.trace_invariant (hg.exists_ortho x).choose_spec hb
    (Current.baseDifferential hg.toSmoothMetric D Z (hZ.mdifferentiable (by simp) x)))

omit hZ [FiniteDimensional ℝ E] [Fintype ι] in
theorem frame_ortho (hX : IsLocalFrameOn I E ∞ X U) (hx : x ∈ U)
    (ho : ∀ i j, g x (X i x) (X j x) = if i = j then 1 else 0) :
    OrthoFrame (g x).toBilinForm (hX.toBasisAt hx) := by
  intro i j
  rw [hX.toBasisAt_coe,hX.toBasisAt_coe]
  exact ho i j

theorem adjoint_in_frame (ho : IsOpen U) (hx : x ∈ U)
    (hX : IsLocalFrameOn I E ∞ X U)
    (he : ∀ i j, g x (X i x) (X j x) = if i = j then 1 else 0) :
    adjoint hg D Z hZ x = -∑ i, (D (fun p => Z p (X i p)) x (X i x) -
      Z x (hg.vectorDerivative (X i) x (X i x))) := by
  rw [adjoint_eq_trace hg D hZ (frame_ortho hX hx he)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  rw [hX.toBasisAt_coe,Current.baseDifferential_apply _ _ _ _
    ((hX.contMDiffAt ho hx i).mdifferentiableAt (by simp))]

omit [FiniteDimensional ℝ E] in
theorem eval_smooth {Y : ∀ p : M, TangentSpace I p}
    (hY : SmoothOn Y U) :
    ContMDiffOn I ((I).prod 𝓘(ℝ,A)) ∞
      (fun p => TotalSpace.mk' A p (Z p (Y p))) U :=
  ContMDiffOn.clm_bundle_apply (b := id) (ϕ := Z) (v := Y) hZ.contMDiffOn hY

theorem adjoint_smooth (hD : Current.SmoothConnection D) :
    ContMDiff I ((I).prod 𝓘(ℝ,A)) ∞
      (fun x => TotalSpace.mk' A x (adjoint hg D Z hZ x)) := by
  intro x
  obtain ⟨U,X,ho,hx,hX,he,_⟩ := hg.normal_frame x
  let r (i : Fin (finrank ℝ E)) (p : M) :=
    D (fun q => Z q (X i q)) p (X i p) - Z p (hg.vectorDerivative (X i) p (X i p))
  have hr (i) : ContMDiffOn I ((I).prod 𝓘(ℝ,A)) ∞ (T% (r i)) U := by
    have H := hX.contMDiffOn i
    exact (Current.smooth_along D (hD U ho) (eval_smooth hZ H) H).sub_section
      (eval_smooth hZ (hg.cov_smooth ho H H))
  have hs := (ContMDiffOn.sum_section (s := Finset.univ) (t := r) (fun i _ => hr i)).neg_section
  apply (hs.contMDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' A y) (adjoint_in_frame hg D hZ ho hy hX (he y hy))

theorem adjoint_supported [T2Space M] (hk : Supported Z) : Supported (adjoint hg D Z hZ) := by
  obtain ⟨K,hK,h⟩ := hk
  refine ⟨K,hK,fun x hx => ?_⟩
  obtain ⟨U,X,ho,hu,hX,he,_⟩ := hg.normal_frame x
  rw [adjoint_in_frame hg D hZ ho hu hX (he x hu),neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  have hi := ((eval_smooth hZ (hX.contMDiffOn i)).contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp)
  have heq : ∀ᶠ p in 𝓝 x, Z p (X i p) = (0 : ∀ q, P q) p := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with p hp
    rw [h p hp,zero_apply]
    rfl
  have hz := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hi
    (mdifferentiableAt_zeroSection ℝ P) univ_mem heq
  change _ = D 0 x at hz
  rw [hz,D.zero,h x hx,zero_apply,Pi.zero_apply,zero_apply,sub_zero]

end Curvature.Heat.Hermitian.Parts
