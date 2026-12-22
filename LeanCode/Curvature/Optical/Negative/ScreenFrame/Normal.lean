import Curvature.Optical.Negative.ScreenFrame.Rotation

/-!
# A screen frame normal at one point

For `st:fd109-2:screen-frame`, prescribe the entire ambient differential
of the rotation angle in a chart. The skew connection form has just
one independent entry. The rotation fixes the prescribed frame at
the centre and cancels that entry in every direction there.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g}
    {U W : Set M} {s : ScreenField hg U} {p : M}
    {e : Fin 2 → TangentField E M}

local notation "I" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

theorem IsFrame.restrict (h : s.IsFrame e) (ho : IsOpen W) (hw : W ⊆ U) :
    (s.restrict ho hw).IsFrame e :=
  ⟨fun i => ⟨(h.vector i).1.mono hw,fun q hq => (h.vector i).2 q (hw hq)⟩,
    fun q hq => h.ortho q (hw hq),h.rank⟩

private theorem angle (s : ScreenField hg U) (e : Fin 2 → TangentField E M) (p : M) :
    ∃ θ : M → ℝ, ContMDiffOn I R ∞ θ (chartAt E p).source ∧ θ p = 0 ∧
      ∀ X, Curvature.act X θ p = -s.omega e X 0 1 p := by
  let ξ := chartAt E p
  have hξ : ξ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hx : p ∈ ξ.source := mem_chart_source _ _
  let F := Atlas.differential hξ hx
  let L : TangentSpace I p →ₗ[ℝ] ℝ :=
    -((hg.flat p (e 1 p)).comp
      ((s.fibre p).proj.comp (hg.vectorDerivative (e 0) p).toLinearMap))
  let D := (L.comp F.symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
  let θ₀ := fun x => D x - D (ξ p)
  have hc : ContDiff ℝ ∞ θ₀ := D.contDiff.sub contDiff_const
  refine ⟨θ₀ ∘ ξ,hc.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hξ),
    sub_self _,?_⟩
  intro X
  rw [act_coord hξ hx (a := θ₀) EventuallyEq.rfl (hc.differentiable (by simp) _) X]
  have hd : fderiv ℝ θ₀ (ξ p) = D := by unfold θ₀; rw [fderiv_sub_const,D.fderiv]
  rw [hd]
  change L (F.symm (F (X p))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg Neg.neg (hg.symm p (e 1 p) (s.vectorDerivative X (e 0) p))

theorem IsFrame.derivative_rotate (he : s.IsFrame e) (hp : p ∈ U)
    {θ : M → ℝ} (hθ : ContMDiffOn I R ∞ θ U) (h₀ : θ p = 0)
    (hd : ∀ X, Curvature.act X θ p = -s.omega e X 0 1 p)
    (X : TangentField E M) (i : Fin 2) :
    s.vectorDerivative X (ScreenField.rotate θ e i) p = 0 := by
  have hz (j : Fin 2) : s.omega e X j j p = 0 := by
    linarith only [he.skew hp X j j]
  fin_cases i
  · change s.vectorDerivative X (turn θ (e 0) (e 1)) p = 0
    rw [derivative_turn hp hθ h₀ (he.vector 0) (he.vector 1),hd,he.expansion hp X 0,
      Fin.sum_univ_two,hz,zero_smul,zero_add,neg_smul,add_neg_cancel]
  · have hh : (-θ) p = 0 := by rw [Pi.neg_apply,h₀,neg_zero]
    have hn : Curvature.act X (-θ) p = s.omega e X 0 1 p := by
      rw [← neg_neg (s.omega e X 0 1 p),← hd,Curvature.act,mvfderiv_neg,neg_apply]
      rfl
    change s.vectorDerivative X (turn (-θ) (e 1) (e 0)) p = 0
    rw [derivative_turn (θ := -θ) hp hθ.neg hh (he.vector 1) (he.vector 0),hn,he.expansion hp X 1,
      Fin.sum_univ_two,hz,zero_smul,add_zero,he.skew hp X 1 0,neg_smul,neg_add_cancel]

theorem normal_frame (s : ScreenField hg U) (hp : p ∈ U)
    (b : Basis (Fin 2) ℝ (s.fibre p).plane) (hb : Observer.OrthoFrame (s.fibre p).gamma b) :
    ∃ (W : Set M) (ho : IsOpen W) (hw : W ⊆ U) (e : Fin 2 → TangentField E M),
      p ∈ W ∧ (s.restrict ho hw).IsFrame e ∧ (∀ i, e i p = (b i).val) ∧
        ∀ X i, s.vectorDerivative X (e i) p = 0 := by
  obtain ⟨V,ho,hv,Y,hp',hY,hYY⟩ := s.extend_ortho hp b hb Finset.univ
  have hF : (s.restrict ho hv).IsFrame Y := by
    refine ⟨fun i => (hY i (Finset.mem_univ _)).1,
      fun q hq i j => hYY q hq i (Finset.mem_univ _) j (Finset.mem_univ _),?_⟩
    letI := tangent_finite I p
    have hh := finrank_eq_card_basis b
    rw [(s.validAt hp).finrank_plane,tangent_finrank] at hh
    exact hh.symm
  obtain ⟨θ,hθ,h₀,hd⟩ := angle s Y p
  let W := V ∩ (chartAt E p).source
  have hW : IsOpen W := ho.inter (chartAt E p).open_source
  have hw : W ⊆ V := inter_subset_left
  have h : (s.restrict hW (hw.trans hv)).IsFrame Y := hF.restrict hW hw
  have hs : ContMDiffOn I R ∞ θ W := hθ.mono inter_subset_right
  have hm : p ∈ W := ⟨hp',mem_chart_source _ _⟩
  refine ⟨W,hW,hw.trans hv,rotate θ Y,hm,h.rotate hs,?_,h.derivative_rotate hm hs h₀ hd⟩
  intro i
  refine Eq.trans ?_ (hY i (Finset.mem_univ _)).2
  fin_cases i
  · exact turn_zero h₀ _ _
  exact turn_zero (θ := -θ) (p := p) (by simp [h₀]) _ _

end Curvature.Optical.ScreenField
