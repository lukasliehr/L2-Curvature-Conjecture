import Curvature.Geometry.Current.Hom
import Curvature.Geometry.Current.Algebra

/-!
# Differentiating the moving current

We use the metric derivative formula in the target bundle. Each of the two
moving inputs contributes both a first derivative and a frame-motion term.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Current

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {ι : Type*} [Fintype ι] {p : M}

theorem derivative_sum {f : ι → M → ℝ} (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) p)
    (X : TangentSpace I p) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun q => ∑ i, f i q) p ∧
    mvfderiv I (fun q => ∑ i, f i q) p X = ∑ i, mvfderiv I (f i) p X := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [mdifferentiableAt_const, mvfderiv]; rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hf i).add ih.1, ?_⟩
    rw [mvfderiv_fun_add (hf i) ih.1, add_apply, ih.2]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {W : M → Type*} [TopologicalSpace (TotalSpace B W)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [FiberBundle B W] [VectorBundle ℝ B W]

/-- Components of the current in a local orthonormal frame. -/
def component (Z : ι → ∀ q, W q) (P : ι → ι → ∀ q, W q) (i : ι) (q : M) : ℝ :=
  ∑ j, (⟪Z j q, P j i q⟫ - ⟪Z i q, P j j q⟫)

variable [ContMDiffVectorBundle 1 B W I] [IsContMDiffRiemannianBundle I 1 B W]
    [FiniteDimensional ℝ B]

set_option backward.isDefEq.respectTransparency false in
theorem component_deriv {D : CovariantDerivative I B W} (hD : D.IsMetricCompatible)
    (X : ι → ∀ q : M, TangentSpace I q) (Z : ι → ∀ q, W q) (P : ι → ι → ∀ q, W q)
    (hZ : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, B)) (T% (Z i)) p)
    (hP : ∀ i j, MDifferentiableAt I (I.prod 𝓘(ℝ, B)) (T% (P i j)) p)
    (i : ι) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (component Z P i) p ∧
    mvfderiv I (component Z P i) p (X i p) =
      ∑ j, (⟪along D (X i) (Z j) p, P j i p⟫ + ⟪Z j p, along D (X i) (P j i) p⟫ -
        (⟪along D (X i) (Z i) p, P j j p⟫ + ⟪Z i p, along D (X i) (P j j) p⟫)) := by
  have H (a j k : ι) : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun q => ⟪Z a q, P j k q⟫) p :=
    MDifferentiableAt.inner_bundle (b := id) (v := Z a) (w := P j k) (hZ a) (hP j k)
  have he := derivative_sum (fun j => (H j j i).sub (H i j j)) (X i p)
  refine ⟨he.1, he.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro j _
  rw [mvfderiv_sub (H j j i) (H i j j), sub_apply,
    hD.mvfderiv_inner_eq (X i) (hZ j) (hP j i),
    hD.mvfderiv_inner_eq (X i) (hZ i) (hP j j)]
  rfl

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
    [FiniteDimensional ℝ A] [ContMDiffVectorBundle 1 A V I] [IsManifold I 1 M]
    {D : CovariantDerivative I A V} {D' : CovariantDerivative I B W}
    {F : ∀ q, V q →L[ℝ] W q} {U : Set M}

/-- The induced first derivative with its second slot arbitrary in the fibre. -/
def homMap (D : CovariantDerivative I A V) (D' : CovariantDerivative I B W)
    (F : ∀ q, V q →L[ℝ] W q)
    (hF : MDifferentiableAt I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) p)
    (X : ∀ q : M, TangentSpace I q) : V p →ₗ[ℝ] W p :=
  (TensorialAt.mkHom _ p (tensorial_diffHom D D' F hF X)).toLinearMap

omit [IsManifold I 1 M] [FiniteDimensional ℝ B] [ContMDiffVectorBundle 1 B W I]
    [IsContMDiffRiemannianBundle I 1 B W] in
theorem homMap_apply
    (hF : MDifferentiableAt I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) p)
    (X : ∀ q : M, TangentSpace I q) {s : ∀ q, V q}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% s) p) :
    homMap D D' F hF X (s p) = diffHom D D' F X s p :=
  TensorialAt.mkHom_apply (tensorial_diffHom D D' F hF X) hs

/-- The commutator on a section in two directions whose bracket vanishes at `p`. -/
def commutator (D : CovariantDerivative I A V)
    (X Y : ∀ q : M, TangentSpace I q) (s : ∀ q, V q) (p : M) : V p :=
  along D X (along D Y s) p - along D Y (along D X s) p

omit [FiniteDimensional ℝ A] [ContMDiffVectorBundle 1 A V I] [FiniteDimensional ℝ B] [ContMDiffVectorBundle 1 B W I]
    [IsContMDiffRiemannianBundle I 1 B W] in
theorem diffHom_commute
    (hD : ContMDiffCovariantDerivativeOn A ∞ D.toFun U)
    (hD' : ContMDiffCovariantDerivativeOn B ∞ D'.toFun U)
    (ho : IsOpen U) (hp : p ∈ U)
    (hF : ContMDiffOn I (I.prod 𝓘(ℝ, A →L[ℝ] B)) ∞
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) U)
    {X Y : ∀ q : M, TangentSpace I q} {s : ∀ q, V q}
    (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U) :
    along D' X (diffHom D D' F Y s) p - diffHom D D' F Y (along D X s) p -
      (along D' Y (diffHom D D' F X s) p - diffHom D D' F X (along D Y s) p) =
    commutator D' X Y (imageSection F s) p - F p (commutator D X Y s p) := by
  have ht := smooth_imageSection F hF hs
  have h₁ := ((smooth_along D' hD' ht hY).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have h₂ := ((smooth_imageSection F hF (smooth_along D hD hs hY)).contMDiffAt
    (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have h₃ := ((smooth_along D' hD' ht hX).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have h₄ := ((smooth_imageSection F hF (smooth_along D hD hs hX)).contMDiffAt
    (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  unfold diffHom commutator
  rw [along_sub D' h₁ h₂, along_sub D' h₃ h₄, map_sub]
  simp only [Pi.sub_apply, imageSection]
  abel

end Curvature.Current
