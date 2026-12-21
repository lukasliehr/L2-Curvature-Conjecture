import Curvature.Measure.Coarea.Temporal.Chart

/-!
# Restriction of C¹ temporal coordinates to a smooth level

The restricted spatial map has injective differential, as the time
component of the ambient differential vanishes along the slice. The
ordinary inverse function theorem in one smooth slice chart gives a
C¹ inverse into the given slice manifold. Thus the original induced
volume applies without changing the differentiable structure.

See `st:coarea:temporal-density`.
-/

open Filter Set Module Manifold
open scoped Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M]

local notation "S" => 𝓘(ℝ,V)

/-- A convenient chart test for a parametrization of the slice. -/
private theorem inverse_chart {P : Type*} [TopologicalSpace P] [ChartedSpace V P]
    [FiniteDimensional ℝ V] [IsManifold S ∞ P] (Y : PartialEquiv V P)
    (ht : IsOpen Y.target) (hf : ContMDiffOn S S 1 Y.invFun Y.target)
    (hi : ∀ x ∈ Y.target, Function.Injective (mfderiv S S Y.invFun x)) :
    ContMDiffOn S S 1 Y.toFun Y.source := by
  intro y hy
  let x := Y.toFun y
  have hx : x ∈ Y.target := Y.map_source hy
  let c := chartAt V x
  let g := Y.invFun ∘ c.symm
  let O := c.target ∩ c.symm ⁻¹' Y.target
  have ho : IsOpen O := c.isOpen_inter_preimage_symm ht
  have hc : x ∈ c.source := mem_chart_source _ _
  have hx' : c x ∈ O := ⟨c.map_source hc,by rw [mem_preimage,c.left_inv hc]; exact hx⟩
  have hs : ContMDiffOn S S 1 c.symm c.target := contMDiffOn_chart_symm
  have hg : ContDiffOn ℝ 1 g O :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp (hs.mono inter_subset_left) inter_subset_right)
  have hd : Function.Injective (fderiv ℝ g (c x)) := by
    have H := hi x hx
    rw [((hf.contMDiffAt (ht.mem_nhds hx)).mdifferentiableAt one_ne_zero).mfderiv] at H
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ] at H
    exact H
  obtain ⟨e,he,hce,heO,_,hinv⟩ := smoothLocalInverse_of_injective ho hx' hg le_rfl hd
  have hym : y ∈ e.target := by
    have h : e (c x) = y := by
      rw [he,show g (c x) = Y.invFun (c.symm (c x)) from rfl,c.left_inv hc]
      exact Y.left_inv hy
    exact h ▸ e.map_source hce
  have hh : ContMDiffOn S S 1 (c.symm ∘ e.symm) e.target :=
    hs.comp hinv.contMDiffOn (fun _ hz => (heO (e.map_target hz)).1)
  apply (hh.contMDiffAt (e.open_target.mem_nhds hym)).contMDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hym)] with z hz
    have hz' : c.symm (e.symm z) ∈ Y.target := (heO (e.map_target hz)).2
    have he' : Y.invFun (c.symm (e.symm z)) = z := by
      change g (e.symm z) = z
      rw [← he,e.right_inv hz]
    exact (congrArg Y.toFun he'.symm).trans (Y.right_inv hz')
  · change x = c.symm (e.symm y)
    have h : e (c x) = y := by
      rw [he,show g (c x) = Y.invFun (c.symm (c x)) from rfl,c.left_inv hc]
      exact Y.left_inv hy
    rw [← h,e.left_inv hce,c.left_inv hc]

namespace TemporalChart

variable {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {t : M → ℝ}
    {D : E ≃L[ℝ] ℝ × V} (X : TemporalChart I t D)

def sectionSource (r : ℝ) : Set V := (fun y => D.symm (r,y)) ⁻¹' X.source

theorem section_open (r : ℝ) : IsOpen (X.sectionSource r) :=
  X.source_open.preimage (D.symm.continuous.comp (continuous_const.prodMk continuous_id))

variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j) (r : J)

include h

theorem section_mem {y : V} (hy : y ∈ X.sectionSource r) :
    X.toFun (D.symm (r.val,y)) ∈ range (j r) := by
  rw [h.levels]
  change t (X.toFun (D.symm (r.val,y))) = r.val
  rw [X.time _ hy,D.apply_symm_apply]

theorem section_coord {x : P r} (hx : j r x ∈ X.target) :
    D.symm (r.val,(D (X.invFun (j r x))).2) = X.invFun (j r x) := by
  apply D.injective
  rw [D.apply_symm_apply]
  exact Prod.ext ((X.inv_time hx).trans (h.level r x)).symm rfl

variable [Nonempty (P r)]

def sectionMap : PartialEquiv V (P r) where
  source := X.sectionSource r
  target := j r ⁻¹' X.target
  toFun y := Function.invFun (j r) (X.toFun (D.symm (r.val,y)))
  invFun x := (D (X.invFun (j r x))).2
  map_source' y hy := by
    rw [mem_preimage,Function.invFun_eq (X.section_mem h r hy)]
    exact X.map_source' hy
  map_target' x hx := by
    rw [sectionSource,mem_preimage,X.section_coord h r hx]
    exact X.map_target' hx
  left_inv' y hy := by
    rw [Function.invFun_eq (X.section_mem h r hy),X.left_inv' hy,D.apply_symm_apply]
  right_inv' x hx := by
    rw [X.section_coord h r hx,X.right_inv' hx,Function.leftInverse_invFun (h.embedding r).injective x]

theorem section_regular : ContMDiffOn S S 1 (X.sectionMap h r).invFun (j r ⁻¹' X.target) := by
  let L := (ContinuousLinearMap.snd ℝ ℝ V).comp D.toContinuousLinearMap
  have hf : ContMDiff S I 1 (j r) := (h.smooth r).of_le (by simp)
  have hc : ContMDiff 𝓘(ℝ,E) S 1 L := L.contDiff.contMDiff
  exact hc.comp_contMDiffOn (X.coordinates.comp hf.contMDiffOn fun _ hz => hz)

theorem section_injective {x : P r} (hx : j r x ∈ X.target) :
    Function.Injective (mfderiv S S (X.sectionMap h r).invFun x) := by
  let L := (ContinuousLinearMap.snd ℝ ℝ V).comp D.toContinuousLinearMap
  let K := (ContinuousLinearMap.fst ℝ ℝ V).comp D.toContinuousLinearMap
  have hf := (h.smooth r).mdifferentiable (by simp) x
  have hc := (X.coordinates.contMDiffAt (X.target_open.mem_nhds hx)).mdifferentiableAt
    one_ne_zero
  have hl := L.differentiableAt.mdifferentiableAt (x := X.invFun (j r x))
  have hk := K.differentiableAt.mdifferentiableAt (x := X.invFun (j r x))
  have he : K ∘ X.invFun =ᶠ[𝓝 (j r x)] t :=
    (X.target_open.eventually_mem hx).mono fun _ hz => X.inv_time hz
  have ht := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ hk hc,mfderiv_eq_fderiv,K.fderiv] at ht
  have hi : Function.Injective (X.coordD (j r x)) := by
    have H (p : M) (hp : p ∈ X.target) : Function.Injective (X.coordD p) := by
      obtain ⟨z,hz,rfl⟩ := X.toPartialEquiv.surjOn hp
      exact Function.LeftInverse.injective (X.paramD_coordD hz)
    exact H _ hx
  change Function.Injective (mfderiv S S (L ∘ X.invFun ∘ j r) x)
  rw [mfderiv_comp x hl (hc.comp x hf),mfderiv_comp x hc hf,mfderiv_eq_fderiv,L.fderiv]
  intro u v huv
  apply h.immersion r x
  apply hi
  apply D.injective
  refine Prod.ext ?_ huv
  have hzero (w) : K (X.coordD (j r x) (mfderiv S I (j r) x w)) = 0 :=
    (DFunLike.congr_fun ht _).trans (h.dt_slice r x w)
  exact (hzero u).trans (hzero v).symm

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

def sectionCoordinates : MetricCoordinates S (P r) where
  toPartialEquiv := X.sectionMap h r
  source_borel := by
    letI := borel V
    letI : BorelSpace V := ⟨rfl⟩
    exact (X.section_open r).measurableSet
  source_unique := (X.section_open r).uniqueDiffOn
  target_open := X.target_open.preimage (h.embedding r).continuous
  parametrization := inverse_chart (X.sectionMap h r)
    (X.target_open.preimage (h.embedding r).continuous)
    (X.section_regular h r) (fun _ hx => X.section_injective h r hx)
  coordinates := X.section_regular h r

theorem section_apply {y : V} (hy : y ∈ X.sectionSource r) :
    j r ((X.sectionCoordinates h r).toFun y) = X.toFun (D.symm (r.val,y)) :=
  Function.invFun_eq (X.section_mem h r hy)

theorem section_form {y : V} (hy : y ∈ X.sectionSource r) (u v : V) :
    (X.sectionCoordinates h r).form (inducedField S I (j r) g) y u v =
      X.form g (D.symm (r.val,y)) (D.symm (0,u)) (D.symm (0,v)) := by
  let Y := X.sectionCoordinates h r
  let A := fun y : V => D.symm (r.val,y)
  let B := D.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ V)
  have hd : HasFDerivAt A B y :=
    D.symm.toContinuousLinearMap.hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) r.val y).prodMk (hasFDerivAt_id _))
  have he : j r ∘ Y.toFun =ᶠ[𝓝 y] X.toFun ∘ A :=
    ((X.section_open r).eventually_mem hy).mono fun _ hz => X.section_apply h r hz
  have h₁ := (Y.parametrization.contMDiffAt ((X.section_open r).mem_nhds hy)).mdifferentiableAt
    one_ne_zero
  have h₂ := (X.parametrization.contMDiffAt (X.source_open.mem_nhds hy)).mdifferentiableAt
    one_ne_zero
  have HH := he.mfderiv_eq (I := S) (I' := I)
  rw [mfderiv_comp _ ((h.smooth r).mdifferentiable (by simp) _) h₁,
    mfderiv_comp (f := A) y h₂ hd.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hd.fderiv] at HH
  rw [MetricCoordinates.form_apply,MetricCoordinates.form_apply,inducedField_apply]
  have hY : (X.sectionCoordinates h r).source ∈ 𝓝 y := (X.section_open r).mem_nhds hy
  simp only [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds hY,
    mfderivWithin_of_mem_nhds (X.source_open.mem_nhds hy)]
  change g (j r (Y.toFun y)) ((mfderiv S I (j r) (Y.toFun y)).comp (mfderiv S S Y.toFun y) u)
    ((mfderiv S I (j r) (Y.toFun y)).comp (mfderiv S S Y.toFun y) v) = _
  rw [HH,show j r (Y.toFun y) = _ from X.section_apply h r hy]
  rfl

end TemporalChart
end Curvature.Coarea
