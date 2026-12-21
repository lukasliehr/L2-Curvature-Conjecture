import Curvature.Measure.Coarea.SpacetimeChart.Slice

/-!
# The (s,y) and y charts inside every slice

For st:coarea:spacetime-chart, the coordinate restriction differentiates
within the original side in spacetime, and on an open set in the slice.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.SpacetimeChart
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {J : Time.Domain} {t u : M → ℝ} {D : E ≃L[ℝ] (ℝ × ℝ) × Plane}
    (X : SpacetimeChart I J t u D) (Q : V ≃L[ℝ] ℝ × Plane)

local notation "S" => 𝓘(ℝ,V)


theorem smooth_inverse {P : Type*} [TopologicalSpace P] [ChartedSpace V P]
    [FiniteDimensional ℝ V] [IsManifold S ∞ P] (Y : PartialEquiv V P)
    (ht : IsOpen Y.target) (hf : ContMDiffOn S S ∞ Y.invFun Y.target)
    (hi : ∀ x ∈ Y.target, Function.Injective (mfderiv S S Y.invFun x)) :
    ContMDiffOn S S ∞ Y.toFun Y.source := by
  intro y hy
  let x := Y.toFun y
  have hx : x ∈ Y.target := Y.map_source hy
  let c := chartAt V x
  let g := Y.invFun ∘ c.symm
  let O := c.target ∩ c.symm ⁻¹' Y.target
  have ho : IsOpen O := c.isOpen_inter_preimage_symm ht
  have hc : x ∈ c.source := mem_chart_source _ _
  have hx' : c x ∈ O := ⟨c.map_source hc,by rw [mem_preimage,c.left_inv hc]; exact hx⟩
  have hs : ContMDiffOn S S ∞ c.symm c.target := contMDiffOn_chart_symm
  have hg : ContDiffOn ℝ ∞ g O :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp (hs.mono inter_subset_left) inter_subset_right)
  have hd : Function.Injective (fderiv ℝ g (c x)) := by
    have H := hi x hx
    rw [((hf.contMDiffAt (ht.mem_nhds hx)).mdifferentiableAt (by simp)).mfderiv] at H
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ] at H
    exact H
  obtain ⟨e,he,hce,heO,_,hinv⟩ := smoothLocalInverse_of_injective ho hx' hg (by simp) hd
  have heq : e (c x) = y := by
    rw [he,show g (c x) = Y.invFun (c.symm (c x)) from rfl,c.left_inv hc]
    exact Y.left_inv hy
  have hh : ContMDiffOn S S ∞ (c.symm ∘ e.symm) e.target :=
    hs.comp hinv.contMDiffOn (fun _ hz => (heO (e.map_target hz)).1)
  have hym : y ∈ e.target := heq ▸ e.map_source hce
  apply (hh.contMDiffAt (e.open_target.mem_nhds hym)).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hym)] with z hz
  have hz' : c.symm (e.symm z) ∈ Y.target := (heO (e.map_target hz)).2
  have he' : Y.invFun (c.symm (e.symm z)) = z := by
    change g (e.symm z) = z
    rw [← he,e.right_inv hz]
  exact (congrArg Y.toFun he'.symm).trans (Y.right_inv hz')

variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u) (r : J)

variable [Nonempty (P r)] [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

theorem slice_smooth : ContMDiffOn S S ∞ (X.sliceMap Q h r).toFun (X.sliceSource Q r) :=
  smooth_inverse (X.sliceMap Q h r) (X.target_open.preimage (h.embedding r).continuous)
    (X.slice_regular Q h r) (fun _ hx => X.slice_injective Q h r hx)

def slice : AdaptedChart univ (u ∘ (j r)) Q where
  chart := {
    toPartialEquiv := (X.sliceMap Q h r).symm
    open_source := X.target_open.preimage (h.embedding r).continuous
    open_target := X.slice_open Q r
    continuousOn_toFun := (X.slice_regular Q h r).continuousOn
    continuousOn_invFun := (X.slice_smooth Q h r).continuousOn }
  smooth := (mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨X.slice_regular Q h r,X.slice_smooth Q h r⟩
  subset := subset_univ _
  coordinates x hx := (splitTime_label Q (X.invFun (j r x))).trans (X.inv_label hx)

def sliceCoordinates : MetricCoordinates S (P r) :=
  MetricCoordinates.ofOpen (X.slice Q h r).chart.symm ((X.slice_smooth Q h r).of_le (by simp))
    ((X.slice_regular Q h r).of_le (by simp))

theorem slice_apply {y : V} (hy : y ∈ X.sliceSource Q r) :
    j r ((X.sliceCoordinates Q h r).toFun y) = X.toFun ((splitTime D Q).symm (r.val,y)) :=
  Function.invFun_eq (X.slice_mem Q h r hy)

theorem slice_form {y : V} (hy : y ∈ X.sliceSource Q r) (v w : V) :
    (X.sliceCoordinates Q h r).form (inducedField S I (j r) g) y v w =
      X.metricCoordinates.form g ((splitTime D Q).symm (r.val,y))
        ((splitTime D Q).symm (0,v)) ((splitTime D Q).symm (0,w)) := by
  let Y := X.sliceCoordinates Q h r
  let A := fun y : V => (splitTime D Q).symm (r.val,y)
  let B := (splitTime D Q).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ V)
  have hd : HasFDerivAt A B y :=
    (splitTime D Q).symm.toContinuousLinearMap.hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) r.val y).prodMk (hasFDerivAt_id _))
  have hs : EqOn (j r ∘ Y.toFun) (X.toFun ∘ A) Y.source := fun _ hz => X.slice_apply Q h r hz
  have h₁ := (Y.parametrization y hy).mdifferentiableWithinAt one_ne_zero
  have h₂ := (X.parametrization _ hy).mdifferentiableWithinAt (by simp)
  have hY : Y.source ∈ 𝓝 y := (X.slice_open Q r).mem_nhds hy
  have ha := hd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt (s := Y.source)
  have hm : Y.source ⊆ A ⁻¹' X.source := fun _ hx => hx
  have hc := mfderivWithin_comp y h₂ ha hm (Y.source_unique y hy).uniqueMDiffWithinAt
  have H := mfderiv_comp_mfderivWithin y ((h.smooth r).mdifferentiable (by simp) _)
    h₁ (Y.source_unique y hy).uniqueMDiffWithinAt
  have he : j r ∘ Y.toFun =ᶠ[𝓝 y] X.toFun ∘ A := hs.eventuallyEq_of_mem hY
  rw [mfderivWithin_of_mem_nhds hY, he.mfderiv_eq] at H
  rw [mfderivWithin_of_mem_nhds hY,mfderivWithin_of_mem_nhds hY,
    mfderiv_eq_fderiv, hd.fderiv] at hc
  rw [hc] at H
  rw [MetricCoordinates.form_apply,MetricCoordinates.form_apply,inducedField_apply]
  change g (j r (Y.toFun y)) ((mfderiv S I (j r) (Y.toFun y)).comp (Y.paramD y) v)
    ((mfderiv S I (j r) (Y.toFun y)).comp (Y.paramD y) w) = _
  erw [MetricCoordinates.paramD,← H,show j r (Y.toFun y) = _ from X.slice_apply Q h r hy]
  rfl

theorem section_chart [IsManifold I ∞ M] (s : ℝ) (x : h.sectionDomain r s) :
    letI := (h.embedded r s).charted
    (((X.slice Q h r).slice s).coordinates x) ∈
      maximalAtlas 𝓘(ℝ,Plane) ∞ (h.sectionDomain r s) :=
  (X.slice Q h r).slice_atlas (h.embedded r s) x

end Curvature.Coarea.SpacetimeChart
