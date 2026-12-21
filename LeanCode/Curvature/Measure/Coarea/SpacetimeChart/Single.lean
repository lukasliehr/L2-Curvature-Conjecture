import Curvature.Measure.Coarea.LevelDensity
import Curvature.Measure.Coarea.Temporal.Basic
import Curvature.Geometry.Gram

/-!
# One density factor in relative coordinates

For st:coarea:spacetime-chart use the density lemma first for time
and then inside the time slice for the optical label. This version
allows a boundary and a coordinate frame of arbitrary normalization.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology Matrix
noncomputable section

namespace Curvature.Coarea
open Chart

variable {E V H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [Fintype ι] [DecidableEq ι] {g : BilinearField I M}
    (X : MetricCoordinates I M) (R : E ≃L[ℝ] ℝ × V) (b : Basis ι ℝ V)

def splitBasis : Basis (Unit ⊕ ι) ℝ E :=
  ((Basis.singleton Unit ℝ).prod b).map R.symm.toLinearEquiv

def sliceBlock [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] (g : BilinearField I M) (y : E) : Form V :=
  pullForm (R.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ V)) (X.form g y)

omit [Fintype ι] in
theorem splitBasis_time (x : E) :
    (splitBasis R b).coord (.inl ()) x = (R x).1 := by
  change _ = (LinearMap.fst ℝ ℝ V ∘ₗ R.toLinearEquiv.toLinearMap) x
  suffices (splitBasis R b).coord (.inl ()) =
      (LinearMap.fst ℝ ℝ V ∘ₗ R.toLinearEquiv.toLinearMap) by rw [this]
  apply (splitBasis R b).ext
  intro i
  rw [Basis.coord_apply,Basis.repr_self, Finsupp.single_apply]
  cases i with
  | inl i =>
    simp only [splitBasis, Basis.map_apply, Basis.prod_apply,Sum.elim_inl,
      Function.comp_apply,Basis.singleton_apply,LinearMap.comp_apply]
    change _ = (R (R.symm (1,0))).1
    rw [R.apply_symm_apply]
    simp
  | inr i =>
    simp only [splitBasis, Basis.map_apply, Basis.prod_apply,Sum.elim_inr,LinearMap.comp_apply]
    change _ = (R (R.symm (0,b i))).1
    rw [R.apply_symm_apply]
    simp

omit [Fintype ι] [DecidableEq ι] in
theorem splitBasis_space (i : ι) : splitBasis R b (.inr i) = R.symm (0,b i) := by
  rw [splitBasis,Basis.map_apply,Basis.prod_apply]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem sliceBlock_gram (g : BilinearField I M) (y : E) :
    (gram (X.form g y) (splitBasis R b)).toBlocks₂₂ = gram (sliceBlock X R g y) b := by
  ext i j
  change gram (X.form g y) (splitBasis R b) (.inr i) (.inr j) = _
  rw [gram_apply,gram_apply,splitBasis_space,splitBasis_space]
  rfl

variable [IsManifold I 1 M]

theorem single_density (hg : SmoothMetric I g) {y : E} (hy : y ∈ X.source)
    {f : M → ℝ} (hd : MDifferentiableAt I 𝓘(ℝ,ℝ) f (X.toFun y))
    (hf : ∀ z ∈ X.source, f (X.toFun z) = (R z).1)
    (hq : ∀ v, v ≠ 0 → 0 < sliceBlock X R g y v v)
    {a : ℝ} (ha : 0 < a) (hw : |clockSquare I g f (X.toFun y)| = (a⁻¹)^2) :
    Real.sqrt |(gram (X.form g y) (splitBasis R b)).det| =
      a * Real.sqrt (gram (sliceBlock X R g y) b).det := by
  have hp : 0 < (gram (sliceBlock X R g y) b).det :=
    gram_det_positive b _ (fun _ _ => hg.symm _ _ _) hq
  have hQ : IsUnit (gram (X.form g y) (splitBasis R b)).toBlocks₂₂ := by
    rw [sliceBlock_gram]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp.ne')
  have hz (i : Unit) : EqOn (f ∘ X.toFun) ((splitBasis R b).coord (.inl i)) X.source := by
    cases i
    intro z h
    rw [Function.comp_apply, hf z h, splitBasis_time]
  obtain ⟨_,H⟩ := level_density_chart hg X (splitBasis R b) (fun _ : Unit => f) hy
    (fun _ => hd) hz hQ
  have hh (c : ℝ) : (Matrix.of fun _ _ : Unit => c).det = c := by rw [Matrix.det_unique]; rfl
  rw [sliceBlock_gram,hh,← clockSquare,hw,abs_of_pos hp,
    inv_pow,div_inv_eq_mul] at H
  rw [H,Real.sqrt_mul hp.le,Real.sqrt_sq ha.le,mul_comm]

variable {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

include h

omit [IsManifold I 1 M] [FiniteDimensional ℝ V] in
theorem TemporalSlab.time_density [IsManifold I ∞ M] (R : E ≃L[ℝ] ℝ × W)
    (c : Basis ι ℝ W) {y : E} (hy : y ∈ X.source)
    (ht : ∀ z ∈ X.source, t (X.toFun z) = (R z).1) :
    Real.sqrt |(gram (X.form g y) (splitBasis R c)).det| =
      lapse I g t (X.toFun y) * Real.sqrt (gram (sliceBlock X R g y) c).det := by
  refine single_density X R c h.metric.toSmoothMetric hy (h.clock.mdifferentiable one_ne_zero _)
    ht ?_ (h.lapse_pos _) ?_
  · intro v hv
    let L := (ContinuousLinearMap.fst ℝ ℝ W).comp R.toContinuousLinearMap
    have H := mfderiv_comp_mfderivWithin y (h.clock.mdifferentiable one_ne_zero _)
      ((X.parametrization y hy).mdifferentiableWithinAt one_ne_zero)
      (X.source_unique y hy).uniqueMDiffWithinAt
    have he : EqOn (t ∘ X.toFun) L X.source := fun _ hz => ht _ hz
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_congr he (he hy), L.fderivWithin
      (X.source_unique y hy)] at H
    apply h.spatial_positive (p := X.toFun y) (u := X.paramD y (R.symm (0,v)))
    · have hL : L (R.symm (0,v)) = 0 := by
        change (R (R.symm (0,v))).1 = _
        rw [R.apply_symm_apply]
      exact (DFunLike.congr_fun H _).symm.trans hL
    · exact (map_ne_zero_iff _ (X.paramD_injective hy)).mpr
        ((map_ne_zero_iff _ R.symm.injective).mpr fun h => hv (congrArg Prod.snd h))
  · rw [inv_pow,lapse_sq (h.timelike _),inv_inv,abs_of_neg (h.timelike _)]

end Curvature.Coarea
