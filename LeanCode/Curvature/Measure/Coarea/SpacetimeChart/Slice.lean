import Curvature.Measure.Coarea.SpacetimeChart.Basic

/-!
# Restriction of an adapted chart to any temporal slice

For st:coarea:spacetime-chart, the abstract parametrization of the
whole time slice is fixed in advance. Its inverse is smooth in the
restricted coordinates by invertibility of the spatial differential.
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

def splitTime (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (Q : V ≃L[ℝ] ℝ × Plane) :
    E ≃L[ℝ] ℝ × V :=
  D.trans ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ Plane).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Q.symm))

theorem splitTime_apply (v : E) :
    splitTime D Q v = ((D v).1.1, Q.symm ((D v).1.2,(D v).2)) := rfl

theorem splitTime_symm_apply (r : ℝ) (v : V) :
    (splitTime D Q).symm (r,v) = D.symm ((r,(Q v).1),(Q v).2) := rfl

theorem splitTime_fst (v : E) : (splitTime D Q v).1 = timeRow D v := rfl

theorem splitTime_label (v : E) :
    (Q (splitTime D Q v).2).1 = labelRow D v := by
  rw [splitTime_apply, Q.apply_symm_apply]
  rfl

def sliceSource (r : ℝ) : Set V := (fun z => (splitTime D Q).symm (r,z)) ⁻¹' X.source

theorem slice_open (r : J) : IsOpen (X.sliceSource Q r) := by
  have he : X.sliceSource Q r =
      (fun z => (splitTime D Q).symm (r.val,z)) ⁻¹' X.W := by
    ext z
    rw [sliceSource, X.source_eq, mem_preimage, mem_inter_iff, mem_preimage, mem_preimage,
      ← splitTime_fst Q, ContinuousLinearEquiv.apply_symm_apply, and_iff_left r.property]
  rw [he]
  exact X.open_W.preimage ((splitTime D Q).symm.continuous.comp
    (continuous_const.prodMk continuous_id))

variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u) (r : J)

include h

theorem slice_mem {z : V} (hz : z ∈ X.sliceSource Q r) :
    X.toFun ((splitTime D Q).symm (r.val,z)) ∈ range (j r) := by
  rw [h.levels]
  change t (X.toFun ((splitTime D Q).symm (r.val,z))) = r.val
  rw [X.time _ hz, ← splitTime_fst Q,ContinuousLinearEquiv.apply_symm_apply]

theorem slice_coord {x : P r} (hx : j r x ∈ X.target) :
    (splitTime D Q).symm (r.val,(splitTime D Q (X.invFun (j r x))).2) = X.invFun (j r x) := by
  apply (splitTime D Q).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext ((X.inv_time hx).trans (h.toTemporalSlab.level r x)).symm rfl

variable [Nonempty (P r)]

def sliceMap : PartialEquiv V (P r) where
  source := X.sliceSource Q r
  target := j r ⁻¹' X.target
  toFun z := Function.invFun (j r) (X.toFun ((splitTime D Q).symm (r.val,z)))
  invFun x := (splitTime D Q (X.invFun (j r x))).2
  map_source' y hy := by
    rw [mem_preimage, Function.invFun_eq (X.slice_mem Q h r hy)]
    exact X.map_source' hy
  map_target' x hx := by
    rw [sliceSource, mem_preimage, X.slice_coord Q h r hx]
    exact X.map_target' hx
  left_inv' y hy := by
    rw [Function.invFun_eq (X.slice_mem Q h r hy), X.left_inv' hy,
      ContinuousLinearEquiv.apply_symm_apply]
  right_inv' x hx := by
    rw [X.slice_coord Q h r hx,X.right_inv' hx,Function.leftInverse_invFun (h.embedding r).injective x]

theorem slice_regular : ContMDiffOn S S ∞ (X.sliceMap Q h r).invFun (j r ⁻¹' X.target) := by
  let L := (ContinuousLinearMap.snd ℝ ℝ V).comp (splitTime D Q).toContinuousLinearMap
  exact L.contDiff.contMDiff.comp_contMDiffOn
    (X.coordinates.comp (h.smooth r).contMDiffOn fun _ hz => hz)

theorem slice_injective {x : P r} (hx : j r x ∈ X.target) :
    Function.Injective (mfderiv S S (X.sliceMap Q h r).invFun x) := by
  let L := (ContinuousLinearMap.snd ℝ ℝ V).comp (splitTime D Q).toContinuousLinearMap
  let K := timeRow D
  have hf := (h.smooth r).mdifferentiable (by simp) x
  have hc := (X.coordinates.contMDiffAt (X.target_open.mem_nhds hx)).mdifferentiableAt (by simp)
  have hl := L.differentiableAt.mdifferentiableAt (x := X.invFun (j r x))
  have hk := K.differentiableAt.mdifferentiableAt (x := X.invFun (j r x))
  have he : K ∘ X.invFun =ᶠ[𝓝 (j r x)] t :=
    (X.target_open.eventually_mem hx).mono fun _ hz => X.inv_time hz
  have ht := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ hk hc,mfderiv_eq_fderiv,K.fderiv] at ht
  have hi : Function.Injective (X.metricCoordinates.coordD (j r x)) := by
    have H (p : M) (hp : p ∈ X.target) : Function.Injective (X.metricCoordinates.coordD p) := by
      obtain ⟨z,hz,rfl⟩ := X.toPartialEquiv.surjOn hp
      exact Function.LeftInverse.injective (X.metricCoordinates.paramD_coordD hz)
    exact H _ hx
  change Function.Injective (mfderiv S S (L ∘ X.invFun ∘ j r) x)
  rw [mfderiv_comp x hl (hc.comp x hf),mfderiv_comp x hc hf,mfderiv_eq_fderiv,L.fderiv]
  intro v w hvw
  apply h.immersion r x
  apply hi
  apply (splitTime D Q).injective
  refine Prod.ext ?_ hvw
  have hzero (z) : K (X.metricCoordinates.coordD (j r x) (mfderiv S I (j r) x z)) = 0 :=
    (DFunLike.congr_fun ht _).trans (h.toTemporalSlab.dt_slice r x z)
  exact (hzero v).trans (hzero w).symm

end Curvature.Coarea.SpacetimeChart
