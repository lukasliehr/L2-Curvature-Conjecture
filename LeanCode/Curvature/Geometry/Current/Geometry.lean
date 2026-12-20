import Curvature.Geometry.Current.OneForm

/-!
# Smooth isometries and normal frames for the current

The raised current is defined intrinsically. Its local expression agrees
with the frame formula on the whole frame neighbourhood, so their traces
agree even at a boundary point.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Current

open Observer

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
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {p : M} {U : Set M}
    {D : CovariantDerivative I A V} {D' : CovariantDerivative I B W}
    {F : ∀ q, V q →L[ℝ] W q}
    {J : ∀ q : M, TangentSpace I q ≃L[ℝ] V q}
    {X : ι → ∀ q : M, TangentSpace I q}

theorem divergence_congr (hg : SmoothMetric I g)
    {Y Z : ∀ q : M, TangentSpace I q} (he : ∀ᶠ q in 𝓝 p, Y q = Z q) :
    divergence hg Y p = divergence hg Z p := by
  let χ := extChartAt I p
  have ht := mem_extChartAt_target (I := I) p
  have hl : Tendsto χ.symm (𝓝[χ.target] (χ p)) (𝓝 p) := by
    have H := (continuousOn_extChartAt_symm p) (χ p) ht
    change Tendsto χ.symm (𝓝[χ.target] (χ p)) (𝓝 (χ.symm (χ p))) at H
    rw [χ.left_inv (mem_extChartAt_source p)] at H
    exact H
  have hf : vectorEntry I p Y =ᶠ[𝓝[χ.target] (χ p)] vectorEntry I p Z := by
    filter_upwards [hl.eventually he] with y hy
    exact congrArg (chartD I p _) hy
  have hd := hf.fderivWithin_eq (𝕜 := ℝ) (hf.eq_of_nhdsWithin ht)
  dsimp only [χ] at hd
  unfold divergence SmoothMetric.vectorDerivative vectorDerivativeInChart
  simp only [hd, he.self_of_nhds]

def moved (J : ∀ q : M, TangentSpace I q ≃L[ℝ] V q)
    (X : ι → ∀ q : M, TangentSpace I q) (i : ι) (q : M) : V q := J q (X i q)

/-- The covariant derivative of the identification with both base inputs
evaluated on the moving frame. -/
def derivativeIdentification (hg : SmoothMetric I g) (D : CovariantDerivative I A V)
    (J : ∀ q : M, TangentSpace I q ≃L[ℝ] V q)
    (X : ι → ∀ q : M, TangentSpace I q) (p : M) (i j : ι) : V p :=
  along D (X i) (moved J X j) p - J p (hg.vectorDerivative (X j) p (X i p))

omit [VectorBundle ℝ A V] [ContMDiffVectorBundle ∞ A V I] [FiniteDimensional ℝ A] [Fintype ι] in
theorem motion_eq (hg : SmoothMetric I g) (hn : ∀ i, hg.vectorDerivative (X i) p = 0) :
    motion D X (moved J X) p = derivativeIdentification hg D J X p := by
  funext i j
  simp only [motion, derivativeIdentification, hn, zero_apply, map_zero, sub_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [ContMDiffVectorBundle ∞ A V I] [Fintype ι] in
theorem smooth_moved
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] A)) ∞
      (fun q => TotalSpace.mk' (E →L[ℝ] A) q (J q).toContinuousLinearMap))
    (hX : IsLocalFrameOn I E ∞ X U) (i : ι) :
    ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (moved J X i)) U :=
  ContMDiffOn.clm_bundle_apply (b := id) (ϕ := fun q => (J q).toContinuousLinearMap)
    (v := X i) hJ.contMDiffOn (hX.contMDiffOn i)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [ContMDiffVectorBundle ∞ A V I]
    [VectorBundle ℝ A V] [FiberBundle A V] in
theorem moved_basis [DecidableEq ι]
    (hiso : ∀ q u v, ⟪J q u, J q v⟫ = g q u v)
    (hX : IsLocalFrameOn I E ∞ X U) (hp : p ∈ U)
    (ho : ∀ i j, g p (X i p) (X j p) = if i = j then 1 else 0) :
    ∃ b : OrthonormalBasis ι ℝ (V p), ∀ i, moved J X i p = b i := by
  let b := (hX.toBasisAt hp).map (J p).toLinearEquiv
  have he (i : ι) : b i = J p (X i p) := by
    unfold b
    rw [Basis.map_apply, hX.toBasisAt_coe]
    rfl
  have hb : Orthonormal ℝ b := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [he, he, hiso, ho]
  refine ⟨b.toOrthonormalBasis hb, ?_⟩
  intro i
  rw [Basis.coe_toOrthonormalBasis, he]
  rfl

omit [FiniteDimensional ℝ B] [ContMDiffVectorBundle ∞ B W I] in
theorem divergence_sharp [DecidableEq ι] (hg : IsRiemannian I g)
    (hF : MDifferentiable I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)))
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] A)) ∞
      (fun q => TotalSpace.mk' (E →L[ℝ] A) q (J q).toContinuousLinearMap))
    (ho : IsOpen U) (hp : p ∈ U)
    (hX : IsLocalFrameOn I E ∞ X U)
    (hortho : ∀ q ∈ U, ∀ i j, g q (X i q) (X j q) = if i = j then 1 else 0) :
    divergence hg.toSmoothMetric (sharp hg D D' F hF J) p =
      divergence hg.toSmoothMetric (raised D D' F X (moved J X)) p := by
  apply divergence_congr
  filter_upwards [ho.mem_nhds hp] with q hq
  have hb : OrthoFrame (g q).toBilinForm (hX.toBasisAt hq) := by
    intro i j
    rw [hX.toBasisAt_coe, hX.toBasisAt_coe]
    exact hortho q hq i j
  exact sharp_eq_raised hg hF hb (fun i => (hX.toBasisAt_coe hq i).symm)
    (fun i => ((smooth_moved hJ hX i).contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt
      (by simp)) (fun _ => rfl)

end Curvature.Current
