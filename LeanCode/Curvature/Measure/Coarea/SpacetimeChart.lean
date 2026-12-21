import Curvature.Measure.Coarea.SpacetimeChart.Level
import Curvature.Measure.Coarea.SpacetimeChart.Density
import Curvature.Measure.Coarea.NullSetting

/-!
# Adapted spacetime charts and their densities

Lemma 30.20 (st:coarea:spacetime-chart). The construction takes place
on the given temporal slab. The section chart uses the actual level
subtype of the time slice. Its metric coefficients are precisely the
two free rows and columns, including at the included caps.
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
variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u) (r : J)

open Chart
variable [FiniteDimensional ℝ V] [IsManifold I ∞ M] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

theorem density_at {z : E} (hz : z ∈ X.source) :
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let B := splitBasis Q e
    let A := splitBasis (splitTime D Q) B
    Real.sqrt |(gram (X.metricCoordinates.form g z) A).det| =
      h.n (X.toFun z) * h.b (X.toFun z) * X.Jarea g z ∧
    Real.sqrt (gram (sliceBlock X.metricCoordinates (splitTime D Q) g z) B).det =
      h.b (X.toFun z) * X.Jarea g z := by
  let r : J := ⟨t (X.toFun z),h.values _⟩
  let y := (splitTime D Q z).2
  have he : (splitTime D Q).symm (r.val,y) = z := by
    apply (splitTime D Q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (X.time _ hz) rfl
  have hy : y ∈ X.sliceSource Q r := by rw [sliceSource,mem_preimage,he]; exact hz
  obtain ⟨x,_⟩ := X.slice_mem Q h r hy
  letI : Nonempty (P r) := ⟨x⟩
  have H := X.adapted_density Q h r hy
  have H' := X.section_density Q h r hy
  dsimp only at H H'
  rw [← X.slice_block Q h r hy,he] at H'
  rw [he] at H
  exact ⟨H,H'⟩

variable [Nonempty (P r)]

omit [IsManifold I ∞ M] in
theorem section_target (s : ℝ) :
    ((X.slice Q h r).slice s).target = (fun y => D.symm ((r.val,s),y)) ⁻¹' X.source := by
  ext y
  change (splitTime D Q).symm (r.val,Q.symm (s,y)) ∈ X.source ↔ _
  rw [splitTime_symm_apply,Q.apply_symm_apply]
  rfl

omit [IsManifold I ∞ M] in
theorem section_apply (s : ℝ) (x : h.sectionDomain r s) {y : Plane}
    (hy : D.symm ((r.val,s),y) ∈ X.source) :
    h.sectionInclusion r s ((((X.slice Q h r).slice s).coordinates x).symm y) =
      X.toFun (D.symm ((r.val,s),y)) := by
  have hw : y ∈ ((X.slice Q h r).slice s).target := by rw [X.section_target]; exact hy
  change j r (((X.slice Q h r).slice s).inverseParam x y).val = _
  rw [SliceChart.inverseParam_apply _ _ hw]
  have H := X.slice_apply Q h r (y := Q.symm (s,y)) hw
  rw [splitTime_symm_apply,Q.apply_symm_apply] at H
  exact H

theorem section_form (s : ℝ) (x : h.sectionDomain r s) {y : Plane}
    (hy : D.symm ((r.val,s),y) ∈ X.source) :
    letI := (h.embedded r s).charted
    Atlas.coefficients (((X.slice Q h r).slice s).coordinates x)
      (inducedField 𝓘(ℝ,Plane) I (h.sectionInclusion r s) g) y =
      X.areaForm g (D.symm ((r.val,s),y)) := by
  letI := (h.embedded r s).charted
  have hw : y ∈ ((X.slice Q h r).slice s).target := by rw [X.section_target]; exact hy
  rw [h.section_metric_eq, (h.embedded r s).induced_in_slice _ _ x hw]
  have hB := X.area_block Q h r (y := Q.symm (s,y)) hw
  rw [splitTime_symm_apply,Q.apply_symm_apply] at hB
  rw [← hB]
  let Y := X.sliceCoordinates Q h r
  have h₀ : Y.source ∈ 𝓝 (Q.symm (s,y)) := (X.slice_open Q r).mem_nhds hw
  ext v w
  rw [SliceChart.induced_apply, Atlas.coefficients]
  change _ = inducedField S I (j r) g (Y.toFun (Q.symm (s,y)))
    (Y.paramD (Q.symm (s,y)) (Q.symm (0,v))) (Y.paramD (Q.symm (s,y)) (Q.symm (0,w)))
  rw [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds h₀]
  rfl

end Curvature.Coarea.SpacetimeChart

namespace Curvature.Coarea.NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)

variable [IsManifold I ∞ M]

include h

theorem independent (p : M) :
    LinearIndependent ℝ ![mvfderiv I t p,mvfderiv I u p] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  obtain ⟨v,hv⟩ := h.labels_surjective p (1,0)
  obtain ⟨w,hw⟩ := h.labels_surjective p (0,1)
  have he (z : TangentSpace I p) :
      c 0 * mvfderiv I t p z + c 1 * mvfderiv I u p z = 0 := DFunLike.congr_fun hc z
  fin_cases i
  · simpa only [show mvfderiv I t p v = 1 from congrArg Prod.fst hv,
      show mvfderiv I u p v = 0 from congrArg Prod.snd hv,mul_one,mul_zero,add_zero] using! he v
  · simpa only [show mvfderiv I t p w = 0 from congrArg Prod.fst hw,
      show mvfderiv I u p w = 1 from congrArg Prod.snd hw,mul_one,mul_zero,zero_add] using! he w

theorem interior_chart (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) {p : M} (hp : I.IsInteriorPoint p) :
    ∃ X : SpacetimeChart I J t u D, p ∈ X.target ∧ X.target ⊆ I.interior M ∧ IsOpen X.source := by
  obtain ⟨X,hx⟩ := h.adapted D p
  let V' := timeRow D ⁻¹' interior J.carrier
  have ho : IsOpen V' := isOpen_interior.preimage (timeRow D).continuous
  let Y := X.toPartialEquiv.restr V'
  have he : Y.source = X.W ∩ V' := by
    change X.source ∩ V' = _
    rw [X.source_eq,inter_assoc, inter_eq_right.mpr (preimage_mono interior_subset)]
  have he' : Y.source = Y.source ∩ timeRow D ⁻¹' J.carrier :=
    (inter_eq_left.mpr ((show Y.source ⊆ V' from inter_subset_right).trans
      (preimage_mono interior_subset))).symm
  have ht : IsOpen Y.target :=
    X.coordinates.continuousOn.isOpen_inter_preimage X.target_open ho
  have hw : IsOpen Y.source := he.symm ▸ X.open_W.inter ho
  refine ⟨⟨Y,Y.source,hw,he',ht,X.parametrization.mono inter_subset_left,
    X.coordinates.mono inter_subset_left,fun y hy => X.time y hy.1,
    fun y hy => X.label y hy.1⟩,⟨hx,?_⟩,?_,hw⟩
  · change timeRow D (X.invFun p) ∈ interior J.carrier
    rw [X.inv_time hx]
    exact (h.interior p).mp hp
  · intro q hq
    apply (h.interior q).mpr
    rw [← X.inv_time hq.1]
    exact hq.2

end Curvature.Coarea.NullSetting
