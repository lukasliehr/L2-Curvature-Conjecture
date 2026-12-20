import Curvature.Geometry.Current.Frame
import Curvature.Geometry.Current.Tensorial
import Curvature.Geometry.MetricDefinitions.TangentFrame

/-!
# The divergence estimate in a smooth normal frame

Each curvature term is computed from its given connection. The divergence
is the trace of the geometric covariant derivative of the raised current.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Current

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V W : M → Type*} [TopologicalSpace (TotalSpace A V)] [TopologicalSpace (TotalSpace B W)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [FiberBundle A V] [FiberBundle B W] [VectorBundle ℝ A V] [VectorBundle ℝ B W]
    [ContMDiffVectorBundle ∞ A V I] [ContMDiffVectorBundle ∞ B W I]
    [IsContMDiffRiemannianBundle I 1 B W]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {p : M} {U : Set M}

def raised (D : CovariantDerivative I A V) (D' : CovariantDerivative I B W)
    (F : ∀ q, V q →L[ℝ] W q) (X : ι → ∀ q : M, TangentSpace I q) (u : ι → ∀ q, V q)
    (p : M) : TangentSpace I p :=
  ∑ i, currentComponent D D' F X u i p • X i p

def divergence (hg : SmoothMetric I g) (Z : ∀ q : M, TangentSpace I q) (p : M) : ℝ :=
  LinearMap.trace ℝ _ (hg.vectorDerivative Z p).toLinearMap

def frameCurvature (D : CovariantDerivative I A V)
    (X : ι → ∀ q : M, TangentSpace I q) (p : M) (i j : ι) : V p →ₗ[ℝ] V p :=
  curvatureMap D (X i) (X j) p

variable {D : CovariantDerivative I A V} {D' : CovariantDerivative I B W}
    {F : ∀ q, V q →L[ℝ] W q}
    {X : ι → ∀ q : M, TangentSpace I q} {u : ι → ∀ q, V q}

set_option maxHeartbeats 600000 in
/-- The two conclusions of the moving-current estimate in any normal frame.
Here `u` is the frame transported by the moving isometry. -/
theorem estimateInFrame (hg : SmoothMetric I g)
    (hD : SmoothConnection D) (hD' : SmoothConnection D') (hm : D'.IsMetricCompatible)
    (ho : IsOpen U) (hp : p ∈ U)
    (hF : ContMDiffOn I (I.prod 𝓘(ℝ, A →L[ℝ] B)) ∞
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) U)
    (hX : IsLocalFrameOn I E ∞ X U) (hn : ∀ i, hg.vectorDerivative (X i) p = 0)
    (hu : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (u i)) U)
    (b : OrthonormalBasis ι ℝ (V p)) (hb : ∀ i, u i p = b i)
    (c : OrthonormalBasis κ ℝ (W p)) :
    let h := (hF.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
    let L := fun i => homMap D D' F h (X i)
    let P := first b L
    let Q := motion D X u p
    let R := frameCurvature D X p
    let S := frameCurvature D' X p
    let δ := divergence hg (raised D D' F X u) p - principal P
    |δ| ≤ 4 * (Fintype.card ι : ℝ) ^ 2 *
      ((curvatureLength b R + curvatureLength c S) * mapLength b (F p).toLinearMap ^ 2 +
        pairLength Q * mapLength b (F p).toLinearMap * pairLength P) ∧
    (Q = 0 → δ = ∑ i, ∑ j, curvatureTerm b (F p).toLinearMap R S i j) := by
  let R := frameCurvature D X p
  let S := frameCurvature D' X p
  have hr (i j k : ι) : commutator D (X i) (X j) (u k) p = R i j (b k) := by
    rw [← hb]
    exact (curvatureMap_apply hg hD ho hp (hX.contMDiffOn i) (hX.contMDiffOn j)
      (hn i) (hn j) (hu k)).symm
  have hs (i j k : ι) : commutator D' (X i) (X j) (imageSection F (u k)) p =
      S i j (F p (b k)) := by
    rw [← hb]
    exact (curvatureMap_apply hg hD' ho hp (hX.contMDiffOn i) (hX.contMDiffOn j)
      (hn i) (hn j) (smooth_imageSection F hF (hu k))).symm
  obtain ⟨hJ, hδ⟩ := normalFrame_identity (hD U ho) (hD' U ho) hm ho hp hF
    hX.contMDiffOn hu b hb R S hr hs
  have htrace : divergence hg (raised D D' F X u) p =
      ∑ i, mvfderiv I (currentComponent D D' F X u i) p (X i p) :=
    trace_of_components hg (fun i => (hX.contMDiffAt ho hp i).mdifferentiableAt (by simp))
      hn (hX.toBasisAt hp) (fun i => (hX.toBasisAt_coe hp i).symm) hJ
  dsimp only
  rw [htrace, hδ]
  refine ⟨divergence_estimate b c _ _ _ _ _, fun hQ => ?_⟩
  rw [hQ]
  simp [movingTerm, R, S]

end Curvature.Current
