import Curvature.Atoms.Sheet.SameRange
import Curvature.Measure.Coarea.NullMeasures

/-!
# Optical levels are null faces

For `st:strategyoftheproof:bootstrap` and `st:fd156-1:faces`. On a temporal slab over a compact
interval every level of a phase with the optical equation is an embedded null hypersurface with
boundary in the caps. Its normalized generator is the field `L` of the phase and its face
measure is the measure `n dt dA` of the level. The charts of the level come from charts of the
slab with smooth extensions, so the inclusion has local extensions across both caps.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {J : Time.Domain} {t u : M → ℝ} {s : ℝ}

local notation "R₃" => (𝓡∂ 3)

/-- The chart of the slab under a patch extends smoothly to an open set. -/
def SheetPatch.Extended {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} {p : Sheet u s}
    (C : SheetPatch I J t D p) : Prop :=
  ∃ (a : M) (F : E → E) (O : Set E), IsOpen O ∧ ContDiffOn ℝ ∞ F O ∧
    ∀ y ∈ C.X.source, y ∈ O ∧ C.X.toFun y ∈ (extChartAt I a).source ∧
      extChartAt I a (C.X.toFun y) = F y

namespace SheetAtlas

variable {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} (C : SheetAtlas I J t u D s)

theorem extensions (hC : ∀ p, (C.patch p).Extended) (hI : HasChartExtensions I I (id : M → M)) :
    letI := C.charted
    HasChartExtensions R₃ I (Subtype.val : Sheet u s → M) := by
  letI := C.charted
  intro p q b hp hb
  let P := C.patch q
  obtain ⟨a,F,O,ho,hF,he⟩ := hC q
  have hv (z : Sheet u s) (hz : z ∈ (extChartAt R₃ q).source) :
      P.out (extChartAt R₃ q z) ∈ P.X.source ∧ P.X.toFun (P.out (extChartAt R₃ q z)) = z.val := by
    have h := C.inverse_valid q _ ((extChartAt R₃ q).map_source hz)
    rw [(extChartAt R₃ q).left_inv hz] at h
    exact ⟨h.1,h.2.symm⟩
  have hF' (z : Sheet u s) (hz : z ∈ (extChartAt R₃ q).source) :
      P.out (extChartAt R₃ q z) ∈ O ∧ z.val ∈ (extChartAt I a).source ∧
        extChartAt I a z.val = F (P.out (extChartAt R₃ q z)) := by
    have h := he _ (hv z hz).1
    rwa [(hv z hz).2] at h
  obtain ⟨hm,ha,hx⟩ := hF' p hp
  obtain ⟨w,W,H⟩ := hI p.val a b ha hb
  refine ⟨w ∘ F ∘ P.out,P.out ⁻¹' (O ∩ F ⁻¹' W),
    (hF.continuousOn.isOpen_inter_preimage ho H.isOpen).preimage P.out_smooth.continuous,
    ⟨hm,?_⟩,H.smooth.comp (hF.comp P.out_smooth.contDiffOn fun _ h => h.1) fun _ h => h.2,
    fun z hz h => ?_,fun z hz h => ?_⟩
  · rw [mem_preimage,← hx]
    exact H.mem
  all_goals obtain ⟨_,hs,hy⟩ := hF' z hz
  · exact H.mapsTo z.val hs (by rw [hy]; exact h.2)
  · change w (F (P.out (extChartAt R₃ q z))) = _
    rw [← hy]
    exact H.agrees z.val hs (by rw [hy]; exact h.2)

end SheetAtlas

namespace NullSetting

variable [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : BilinearField I M} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V) I g J t P j u) [IsManifold I ∞ M]

theorem extended_patch (p : Sheet u s) :
    ∃ C : SheetPatch I J t h.spacetimeSplit p, C.Extended := by
  let D := h.spacetimeSplit
  obtain ⟨e,W,he,hw,ho,ht,h₁,h₂,hfull,hlabel⟩ := h.chart_extension D p.val
  let c := extChartAt I p.val
  let Y := (e.symm.restrOpen W ho).toPartialEquiv.trans c.symm
  have hsource : Y.source = W ∩ timeRow D ⁻¹' J.carrier := by
    change (e.target ∩ W) ∩ e.symm ⁻¹' c.target = _
    rw [inter_eq_right.mpr ht]
    exact hfull
  have hs : ContMDiffOn I 𝓘(ℝ,E) ∞ c c.source := by
    unfold c
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have htgt : IsOpen Y.target := hs.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_source _) (e.symm.restrOpen W ho).open_target
  have hf : ContMDiffOn 𝓘(ℝ,E) I ∞ Y.toFun Y.source :=
    (contMDiffOn_extChartAt_symm _).comp (h₂.contMDiffOn.mono (fun _ hz => hz.1.1))
      (fun _ hz => hz.2)
  have hg : ContMDiffOn I 𝓘(ℝ,E) ∞ Y.invFun Y.target :=
    h₁.contMDiffOn.comp (hs.mono (fun _ hz => hz.1)) (fun _ hz => hz.2.1)
  have hy (y) (hy : y ∈ Y.source) : (D y).1 = (t (Y.toFun y),u (Y.toFun y)) := by
    have H := hlabel (e.symm y) hy.2 (e.map_target hy.1.1)
    rw [e.right_inv hy.1.1] at H
    exact H
  obtain ⟨x⟩ := inward_exists (h.values p.val)
  refine ⟨⟨⟨Y,W,ho,hsource,htgt,hf,hg,fun y hz => congrArg Prod.fst (hy y hz).symm,
    fun y hz => congrArg Prod.snd (hy y hz).symm⟩,⟨mem_extChartAt_source p.val,he,hw⟩,x⟩,
    p.val,e.symm,e.target,e.open_target,h₂,fun y hz => ⟨hz.1.1,c.map_target hz.2,c.right_inv hz.2⟩⟩

/-- An atlas of a level whose charts have smooth extensions. -/
def faceAtlas (s : ℝ) : SheetAtlas I J t u h.spacetimeSplit s where
  clock := h.clock.continuous
  patch p := (h.extended_patch p).choose

theorem face_extensions (hI : HasChartExtensions I I (id : M → M)) (s : ℝ) :
    letI := (h.faceAtlas s).charted
    HasChartExtensions R₃ I (Subtype.val : Sheet u s → M) :=
  (h.faceAtlas s).extensions (fun p => (h.extended_patch p).choose_spec) hI

/-- The tangent space of a level is the kernel of the differential of the phase. -/
theorem face_tangent (s : ℝ) (p : Sheet u s) :
    letI := (h.faceAtlas s).charted
    LinearMap.range (mfderiv R₃ I (Subtype.val : Sheet u s → M) p).toLinearMap =
      LinearMap.ker (mvfderiv I u p.val).toLinearMap := by
  letI := (h.faceAtlas s).charted
  letI := (h.faceAtlas s).manifold
  letI := tangent_finite I p.val
  have hd := (h.faceAtlas s).inclusion.mdifferentiable (by simp) p
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    have H := mfderiv_comp_apply p (h.smooth_u.mdifferentiable p.val) hd v
    rw [show (u ∘ (Subtype.val : Sheet u s → M)) = (fun _ => s) from funext fun x => x.property,
      mfderiv_const] at H
    exact H.symm
  · have hn := (mvfderiv I u p.val).toLinearMap.finrank_range_add_finrank_ker
    have ht : Function.Surjective (mvfderiv I u p.val) := fun r => by
      obtain ⟨v,hv⟩ := h.labels_surjective p.val (0,r)
      exact ⟨v,congrArg Prod.snd hv⟩
    rw [LinearMap.range_eq_top.mpr ht,finrank_top,finrank_self,tangent_finrank,h.dimension] at hn
    rw [LinearMap.finrank_range_of_inj ((h.faceAtlas s).immersion p),tangent_finrank]
    simp
    omega

variable {a b : ℝ}

/-- Every level of an optical phase is a null face over the interval of the slab. -/
theorem nullFace (ho : h.Optical) (hI : HasChartExtensions I I (id : M → M)) (hab : a < b)
    (hJ : J.carrier = Icc a b) (s : ℝ) :
    letI := (h.faceAtlas s).charted
    Atoms.NullFace I g t a b (Subtype.val : Sheet u s → M) := by
  letI := (h.faceAtlas s).charted
  letI := (h.faceAtlas s).manifold
  refine ⟨h.dimension,h.metric,h.smooth_t,h.timelike,hab,fun p => hJ ▸ h.values p.val,
    Topology.IsEmbedding.subtypeVal,(h.faceAtlas s).inclusion,h.face_extensions hI s,
    (h.faceAtlas s).immersion,fun p => ?_,fun p hp => ?_⟩
  · have hL : h.L p.val ∈ LinearMap.range
        (mfderiv R₃ I (Subtype.val : Sheet u s → M) p).toLinearMap := by
      rw [h.face_tangent]
      exact h.L_label ho p.val
    obtain ⟨v,hv⟩ := hL
    refine ⟨v,?_,fun w => ?_⟩
    · rintro rfl
      have h₀ : h.L p.val = 0 := hv.symm.trans (map_zero _)
      have h₁ := h.L_T p.val
      rw [h₀,map_zero,zero_apply] at h₁
      norm_num at h₁
    · refine (congrArg (fun x => g p.val x _) hv).trans ((h.L_perp_iff ho _ _).mpr ?_)
      have hw : mfderiv R₃ I (Subtype.val : Sheet u s → M) p w ∈
          LinearMap.ker (mvfderiv I u p.val).toLinearMap := by
        rw [← h.face_tangent]
        exact ⟨w,rfl⟩
      exact hw
  · have hb := ((h.faceAtlas s).boundary p).mp hp
    have hv := h.values p.val
    rw [hJ] at hv hb
    rw [interior_Icc] at hb
    by_contra hn
    rw [not_or] at hn
    exact hb ⟨lt_of_le_of_ne hv.1 (Ne.symm hn.1),lt_of_le_of_ne hv.2 hn.2⟩

/-- The normalized generator of the face is the field of the phase. -/
theorem nullFace_L (ho : h.Optical) (hI : HasChartExtensions I I (id : M → M)) (hab : a < b)
    (hJ : J.carrier = Icc a b) (s : ℝ) (p : Sheet u s) :
    letI := (h.faceAtlas s).charted
    (h.nullFace ho hI hab hJ s).L p = h.L p.val := by
  letI := (h.faceAtlas s).charted
  letI := (h.faceAtlas s).manifold
  refine ((h.nullFace ho hI hab hJ s).unique p _ (fun v => ?_) (h.L_T p.val)).symm
  refine (h.L_perp_iff ho _ _).mpr ?_
  have hw : mfderiv R₃ I (Subtype.val : Sheet u s → M) p v ∈
      LinearMap.ker (mvfderiv I u p.val).toLinearMap := by
    rw [← h.face_tangent]
    exact ⟨v,rfl⟩
  exact hw

end NullSetting
end Curvature.Coarea
