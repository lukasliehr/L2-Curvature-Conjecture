import Curvature.Geometry.Current.Invariant

/-!
# A divergence estimate with a moving isometry

Part 11, Lemma 75.22 (`st:ordinary:current`). At each point, take an orthonormal
normal frame for the base and its image in the source fibre. All scalar
quantities are ordered square sums. The target frame may be arbitrary.
The geometric one-form and its raised field are independent of this choice.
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
    {κ : Type*} [Fintype κ]
    {D : CovariantDerivative I A V} {D' : CovariantDerivative I B W}
    {F : ∀ q, V q →L[ℝ] W q} {J : ∀ q : M, TangentSpace I q ≃L[ℝ] V q}

set_option maxHeartbeats 600000 in
/-- The estimate and the exact parallel-identification case. The constant
`4m²` depends only on the base dimension, and the proof works also at a face.
Only the connection on the output bundle needs metric compatibility. -/
theorem ordinary_current (hg : IsRiemannian I g)
    (hD : SmoothConnection D) (hD' : SmoothConnection D') (hm : D'.IsMetricCompatible)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] A)) ∞
      (fun q => TotalSpace.mk' (E →L[ℝ] A) q (J q).toContinuousLinearMap))
    (hiso : ∀ q u v, ⟪J q u, J q v⟫ = g q u v)
    (hF : ContMDiff I (I.prod 𝓘(ℝ, A →L[ℝ] B)) ∞
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)))
    (p : M) (c : OrthonormalBasis κ ℝ (W p)) :
    ∃ (U : Set M) (X : Fin (finrank ℝ E) → ∀ q : M, TangentSpace I q)
      (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (V p)),
      IsOpen U ∧ p ∈ U ∧ IsLocalFrameOn I E ∞ X U ∧
      (∀ q ∈ U, ∀ i j, g q (X i q) (X j q) = if i = j then 1 else 0) ∧
      (∀ i, hg.vectorDerivative (X i) p = 0) ∧ (∀ i, J p (X i p) = b i) ∧
      let h := hF.mdifferentiable (by simp)
      let L := fun i => homMap D D' F (h p) (X i)
      let P := first b L
      let Q := derivativeIdentification hg.toSmoothMetric D J X p
      let R := frameCurvature D X p
      let S := frameCurvature D' X p
      let δ := divergence hg.toSmoothMetric (sharp hg D D' F h J) p - principal P
      pairLength P ^ 2 = (∑ i, mapLength b (L i) ^ 2) ∧
      |δ| ≤ 4 * (finrank ℝ E : ℝ) ^ 2 *
        ((curvatureLength b R + curvatureLength c S) * mapLength b (F p).toLinearMap ^ 2 +
          pairLength Q * mapLength b (F p).toLinearMap * pairLength P) ∧
      (Q = 0 → δ = ∑ i, ∑ j, curvatureTerm b (F p).toLinearMap R S i j) := by
  obtain ⟨U, X, ho, hp, hX, horth, hn⟩ := hg.normal_frame p
  obtain ⟨b, hb⟩ := moved_basis hiso hX hp (horth p hp)
  have he := estimateInFrame hg.toSmoothMetric hD hD' hm ho hp hF.contMDiffOn hX hn
    (smooth_moved hJ hX) b hb c
  rw [motion_eq hg.toSmoothMetric hn, Fintype.card_fin] at he
  refine ⟨U, X, b, ho, hp, hX, horth, hn, hb, first_sq _ _, ?_⟩
  rw [divergence_sharp hg _ hJ ho hp hX horth]
  exact he

set_option maxHeartbeats 600000 in
/-- `st:ordinary:current` in an arbitrary orthonormal basis at the point, without
special conditions on its derivatives. The ordered lengths use the two arbitrary
orthonormal fibre bases `e` and `c`. -/
theorem ordinary_current_any_basis (hg : IsRiemannian I g)
    (hD : SmoothConnection D) (hD' : SmoothConnection D') (hm : D'.IsMetricCompatible)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] A)) ∞
      (fun q => TotalSpace.mk' (E →L[ℝ] A) q (J q).toContinuousLinearMap))
    (hiso : ∀ q u v, ⟪J q u, J q v⟫ = g q u v)
    (hF : ContMDiff I (I.prod 𝓘(ℝ, A →L[ℝ] B)) ∞
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)))
    (p : M) {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (b : Basis ι ℝ (TangentSpace I p)) (hb : Observer.OrthoFrame (g p).toBilinForm b)
    (e : OrthonormalBasis μ ℝ (V p)) (c : OrthonormalBasis κ ℝ (W p)) :
    let h := hF.mdifferentiable (by simp)
    Bound b e c (finrank ℝ E) (J p).toLinearEquiv.toLinearMap (F p).toLinearMap
      (homDifferential D D' F (h p))
      (baseDifferential hg.toSmoothMetric D (fun q => (J q).toContinuousLinearMap)
        (hJ.mdifferentiable (by simp) p))
      (bundleCurvature hg.toSmoothMetric hD p) (bundleCurvature hg.toSmoothMetric hD' p)
      (divergence hg.toSmoothMetric (sharp hg D D' F h J) p) := by
  obtain ⟨U, X, d, ho, hp, hX, horth, hn, hd, _, hN⟩ :=
    ordinary_current hg hD hD' hm hJ hiso hF p c
  let a := hX.toBasisAt hp
  have ha (i) : a i = X i p := hX.toBasisAt_coe hp i
  have ha' : Observer.OrthoFrame (g p).toBilinForm a := by
    intro i j
    rw [ha, ha]
    exact horth p hp i j
  apply Bound.change (b := a) (e := d) _ ha' hb e
  let h := hF.mdifferentiable (by simp)
  let L := homDifferential D D' F (h p)
  let Q := baseDifferential hg.toSmoothMetric D (fun q => (J q).toContinuousLinearMap)
    (hJ.mdifferentiable (by simp) p)
  let R := bundleCurvature hg.toSmoothMetric hD p
  let S := bundleCurvature hg.toSmoothMetric hD' p
  have hL (i) : L (a i) = homMap D D' F (h p) (X i) := by
    rw [ha]
    ext v
    change diffHom D D' F (extend E (X i p)) (extend A v) p = diffHom D D' F (X i) (extend A v) p
    simp only [diffHom, Pi.sub_apply, imageSection, along, extend_apply_self]
  have hP : (fun i j => pulled L (J p).toLinearEquiv.toLinearMap (a i) (a j)) =
      first d (fun i => homMap D D' F (h p) (X i)) := by
    funext i j
    change L (a i) (J p (a j)) = _
    rw [hL, ha, hd]
    rfl
  have hQ : (fun i j => Q (a i) (a j)) =
      derivativeIdentification hg.toSmoothMetric D J X p := by
    funext i j
    rw [ha, ha]
    exact baseDifferential_apply hg.toSmoothMetric D (hJ.mdifferentiable (by simp) p) _
      ((hX.contMDiffAt ho hp j).mdifferentiableAt (by simp))
  have hR (i j) : R (a i) (a j) = frameCurvature D X p i j := by
    rw [ha, ha]
    exact bundleCurvature_normal hg.toSmoothMetric hD ho hp (hX.contMDiffOn i)
      (hX.contMDiffOn j) (hn i) (hn j)
  have hS (i j) : S (a i) (a j) = frameCurvature D' X p i j := by
    rw [ha, ha]
    exact bundleCurvature_normal hg.toSmoothMetric hD' ho hp (hX.contMDiffOn i)
      (hX.contMDiffOn j) (hn i) (hn j)
  change Bound a d c _ _ _ L Q R S _
  unfold Bound
  dsimp only
  rw [hP, hQ]
  constructor
  · simp_rw [hR, hS]
    exact hN.1
  · intro h0
    have hz : derivativeIdentification hg.toSmoothMetric D J X p = 0 := by
      rw [← hQ, h0]
      rfl
    rw [hN.2 hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hR, hS, ha, ha]
    unfold curvatureTerm
    rw [← hd, ← hd]
    rfl

end Curvature.Current
