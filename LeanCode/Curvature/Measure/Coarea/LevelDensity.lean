import Curvature.Measure.Coarea.FoliationChart.Block
import Curvature.Measure.ChartDensity.Coordinates
import Curvature.Measure.Coarea.Gradient
import Curvature.Geometry.MetricDefinitions.Core

/-!
# Density in an adapted chart

Lemma 30.12 (st:coarea:level-density). The coordinate tangent basis is
indexed by the disjoint sum of level and free directions. The first
formula is intrinsic at a point. The second applies it to coordinate
parametrizations, including relative charts at a face.
-/

open Filter Module Set Matrix
open scoped Manifold ContDiff Matrix
noncomputable section

namespace Curvature.Coarea
open Chart

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem density_schur {G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hG : IsUnit G)
    (hQ : IsUnit G.toBlocks₂₂) :
    IsUnit G⁻¹.toBlocks₁₁ ∧ |G.det| = |G.toBlocks₂₂.det| / |G⁻¹.toBlocks₁₁.det| := by
  have H := inverse_blocks (A := G.toBlocks₁₁) (B := G.toBlocks₁₂)
    (W := G.toBlocks₂₁) hQ (by rw [fromBlocks_toBlocks]; exact hG)
  obtain ⟨hs,hd,hi⟩ := H
  rw [fromBlocks_toBlocks] at hd hi
  rw [hd,hi, toBlocks_fromBlocks₁₁]
  constructor
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [det_nonsing_inv, Ring.inverse_eq_inv]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hs).inv)
  · rw [det_nonsing_inv,Ring.inverse_eq_inv,abs_inv,div_inv_eq_mul,abs_mul]

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I 1 M] {g : BilinearField I M} {p : M}

theorem level_density (hg : SmoothMetric I g)
    (b : Basis (ι ⊕ κ) ℝ (TangentSpace I p)) (z : ι → M → ℝ)
    (hz : ∀ i j, mvfderiv I (z i) p (b j) = if j = Sum.inl i then 1 else 0)
    (hQ : IsUnit (Matrix.of fun i j : κ => g p (b (.inr i)) (b (.inr j)))) :
    let G := Matrix.of fun i j => g p (b i) (b j)
    let Q := Matrix.of fun i j : κ => g p (b (.inr i)) (b (.inr j))
    let Γ := Matrix.of fun i j => g p (gradient I g (z i) p) (gradient I g (z j) p)
    IsUnit Γ ∧ |G.det| = |Q.det| / |Γ.det| := by
  intro G Q Γ
  have he (i : ι) : hg.flat p (gradient I g (z i) p) = b.dualBasis (.inl i) := by
    apply b.ext
    intro j
    rw [hg.flat_apply, hg.gradient_pairing, hz, Basis.dualBasis_apply_self]
  have hi : Γ = G⁻¹.toBlocks₁₁ := by
    ext i j
    unfold Γ
    rw [Matrix.of_apply,
      ← hg.flat_apply, he i, ← LinearEquiv.symm_apply_apply (hg.flat p)
        (gradient I g (z j) p), he j, Tensor.inverse_entry b (hg.flat p) (hg.symm p)]
    rfl
  have hG : IsUnit G := by
    apply (Matrix.isUnit_iff_isUnit_det G).mpr
    apply isUnit_iff_ne_zero.mpr
    have H := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
      (B := (g p).toBilinForm) b).mp (hg.fibre_nondegenerate p)
    have h : G = (g p).toBilinForm.toMatrix b := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
    rwa [h]
  rw [hi]
  exact density_schur hG hQ

theorem level_density_chart (hg : SmoothMetric I g) (X : MetricCoordinates I M)
    (b : Basis (ι ⊕ κ) ℝ E) (z : ι → M → ℝ) {y : E} (hy : y ∈ X.source)
    (hd : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (z i) (X.toFun y))
    (hz : ∀ i, EqOn (z i ∘ X.toFun) (b.coord (.inl i)) X.source)
    (hQ : IsUnit (gram (X.form g y) b).toBlocks₂₂) :
    let G := gram (X.form g y) b
    let p := X.toFun y
    let Γ := Matrix.of fun i j => g p (gradient I g (z i) p) (gradient I g (z j) p)
    IsUnit Γ ∧ |G.det| = |G.toBlocks₂₂.det| / |Γ.det| := by
  let e := (X.paramD_invertible hy).choose
  let B := b.map e.toLinearEquiv
  have hb (i) : B i = X.paramD y (b i) := by
    exact DFunLike.congr_fun (X.paramD_invertible hy).choose_spec (b i)
  have he (i j) : mvfderiv I (z i) (X.toFun y) (B j) = if j = Sum.inl i then 1 else 0 := by
    have h := mfderiv_comp_mfderivWithin y (hd i)
      ((X.parametrization y hy).mdifferentiableWithinAt one_ne_zero)
      (X.source_unique y hy).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_congr (hz i) (hz i hy),
      show (b.coord (.inl i) : E → ℝ) = (b.coord (.inl i)).toContinuousLinearMap from rfl,
      ContinuousLinearMap.fderivWithin _ (X.source_unique y hy)] at h
    rw [hb]
    refine (DFunLike.congr_fun h.symm (b j)).trans ?_
    change b.repr (b j) (.inl i) = _
    simp [Finsupp.single_apply]
  have hG : gram (X.form g y) b = Matrix.of fun i j => g (X.toFun y) (B i) (B j) := by
    ext i j
    rw [gram_apply, Matrix.of_apply, hb, hb]
    rfl
  rw [hG] at hQ
  dsimp only
  rw [hG]
  exact level_density hg B z he hQ

end Curvature.Coarea
