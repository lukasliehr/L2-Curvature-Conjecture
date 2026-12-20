import Curvature.Geometry.Current.Product

/-!
# Normal-frame identity for the moving current

We express each current component as a scalar function on the manifold.
Differentiating these functions uses the two given bundle connections.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Current

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V W : M → Type*} [TopologicalSpace (TotalSpace A V)] [TopologicalSpace (TotalSpace B W)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [FiberBundle A V] [FiberBundle B W] [VectorBundle ℝ A V] [VectorBundle ℝ B W]
    [ContMDiffVectorBundle 1 A V I] [ContMDiffVectorBundle 1 B W I]
    [IsContMDiffRiemannianBundle I 1 B W]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {p : M} {U : Set M}

def currentComponent (D : CovariantDerivative I A V) (D' : CovariantDerivative I B W)
    (F : ∀ q, V q →L[ℝ] W q) (X : ι → ∀ q : M, TangentSpace I q) (u : ι → ∀ q, V q) :
    ι → M → ℝ :=
  component (fun j => imageSection F (u j)) (fun j k => diffHom D D' F (X j) (u k))

def motion (D : CovariantDerivative I A V) (X : ι → ∀ q : M, TangentSpace I q)
    (u : ι → ∀ q, V q) (p : M) (i j : ι) : V p :=
  along D (X i) (u j) p

variable {D : CovariantDerivative I A V} {D' : CovariantDerivative I B W}
    {F : ∀ q, V q →L[ℝ] W q}
    {X : ι → ∀ q : M, TangentSpace I q} {u : ι → ∀ q, V q}

set_option maxHeartbeats 600000 in
theorem normalFrame_identity
    (hD : ContMDiffCovariantDerivativeOn A ∞ D.toFun U)
    (hD' : ContMDiffCovariantDerivativeOn B ∞ D'.toFun U)
    (hm : D'.IsMetricCompatible)
    (ho : IsOpen U) (hp : p ∈ U)
    (hF : ContMDiffOn I (I.prod 𝓘(ℝ, A →L[ℝ] B)) ∞
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) U)
    (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) U)
    (hu : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (u i)) U)
    (b : OrthonormalBasis ι ℝ (V p)) (hb : ∀ i, u i p = b i)
    (R : ι → ι → V p →ₗ[ℝ] V p) (S : ι → ι → W p →ₗ[ℝ] W p)
    (hR : ∀ i j k, commutator D (X i) (X j) (u k) p = R i j (b k))
    (hS : ∀ i j k, commutator D' (X i) (X j) (imageSection F (u k)) p = S i j (F p (b k))) :
    let h := (hF.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
    let L := fun i => homMap D D' F h (X i)
    (∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (currentComponent D D' F X u i) p) ∧
    (∑ i, mvfderiv I (currentComponent D D' F X u i) p (X i p)) - principal (first b L) =
      ∑ i, ∑ j, (curvatureTerm b (F p).toLinearMap R S i j +
        movingTerm b (F p).toLinearMap L (motion D X u p) i j) := by
  let h := (hF.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  let L := fun i => homMap D D' F h (X i)
  let Q := motion D X u p
  let P := fun i j => diffHom D D' F (X i) (u j)
  let Z := fun j => imageSection F (u j)
  let H := fun i j k => along D' (X i) (P j k) p - L j (Q i k)
  have hL (i j : ι) : P i j p = first b L i j := by
    have hu' := ((hu j).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
    unfold first L
    rw [← hb, homMap_apply h _ hu']
  have hQ (i j k : ι) :
      L j (Q i k) = diffHom D D' F (X j) (along D (X i) (u k)) p :=
    homMap_apply h _ (((smooth_along D hD (hu k) (hX i)).contMDiffAt
      (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  have hH (i j k : ι) : H i j k - H j i k =
      S i j (F p (b k)) - F p (R i j (b k)) := by
    unfold H P
    rw [hQ, hQ, diffHom_commute hD hD' ho hp hF (hX i) (hX j) (hu k), hR, hS]
  have hZ (j : ι) : Z j p = F p (b j) := by simp only [Z, imageSection, hb]
  have hZ' (i j : ι) : along D' (X i) (Z j) p = first b L i j + F p (Q i j) := by
    rw [← hL]
    exact (sub_add_cancel _ _).symm
  have hd (i : ι) := component_deriv hm X Z P
    (fun j => ((smooth_imageSection F hF (hu j)).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt
      (by simp))
    (fun j k => ((smooth_diffHom D D' F hD hD' hF (hu k) (hX j)).contMDiffAt
      (ho.mem_nhds hp)).mdifferentiableAt (by simp)) i
  refine ⟨fun i => (hd i).1, ?_⟩
  apply Eq.trans _ (divergence_identity b (F p).toLinearMap L Q H R S hH)
  apply congrArg (· - principal (first b L))
  apply Finset.sum_congr rfl
  intro i _
  apply (hd i).2.trans
  apply Finset.sum_congr rfl
  intro j _
  simp only [differentiatedTerm, H, sub_add_cancel, hL, hZ, hZ']
  rfl

end Curvature.Current
