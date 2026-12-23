import Curvature.Terminal.Collar.Product

/-!
# Window maps into a normal product

For `st:fd198-1:attach-collar`. A normal product `F` on the interval `J` defines the window map
`(v,p) ↦ F(v-σ,p)` near every point of `K × N` whose time lies relatively interior to `J+σ`.
It has open local extensions in the charts, also at an included end of `K`, an invertible
differential, and it pulls the metric back to `-n² dv ⊗ dv` plus the metric of the leaf in the
labels. A field which agrees locally with such a pullback has smooth entries.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.Collar

open Atlas (differential)
open Harmonic (X)
open NormalLapse (leaf)
open ShiftedMetric (dv dv_invertible dv_timeVector model timeVector val_smooth)
open Time (halfModel)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)

section Local

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {a p : M}

/-- A neighbourhood in the manifold is controlled by an open set of the model space. -/
theorem exists_chart_nhds (hp : p ∈ (extChartAt I a).source) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I a p ∈ V ∧
      ∀ q ∈ (extChartAt I a).source, extChartAt I a q ∈ V → q ∈ O := by
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp hO
  let e := chartAt H a
  have hs (q : M) (hq : q ∈ (extChartAt I a).source) : I.symm (extChartAt I a q) = e q :=
    I.left_inv (e q)
  have hs' (q : M) (hq : q ∈ (extChartAt I a).source) : q ∈ e.source := by
    rwa [extChartAt_source] at hq
  refine ⟨I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' U),
    (e.isOpen_inter_preimage_symm ho).preimage I.continuous_symm,?_,fun q hq hV => ?_⟩
  · rw [mem_preimage,hs p hp]
    exact ⟨e.map_source (hs' p hp),by rw [mem_preimage,e.left_inv (hs' p hp)]; exact hm⟩
  · rw [mem_preimage,hs q hq] at hV
    have h := hV.2
    rw [mem_preimage,e.left_inv (hs' q hq)] at h
    exact hU h

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K} {g : BilinearField J N}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold J 1 N]

/-- Smooth entries of a field which is the pullback of a smooth metric near a point. -/
theorem entries_of_local (hg : SmoothMetric J g) {j : M → N} {G : BilinearField I M}
    {f : E → F} {W : Set E} (hp : p ∈ (extChartAt I a).source)
    (hF : ChartRepresentative I J j a (j p) p f W) {O : Set M} (hO : O ∈ 𝓝 p)
    (hj : ∀ z ∈ O, MDifferentiableAt I J j z) (hG : ∀ z ∈ O, G z = inducedField I J j g z) :
    HasSmoothEntriesAt I (finBasis ℝ E) G a p := by
  intro i k
  obtain ⟨V₀,hV₀,hm₀,hc₀⟩ := exists_chart_nhds hp hO
  obtain ⟨Q,V,hQ⟩ := hg.local_extension (j p) (j p) (mem_extChartAt_source _)
  let O' := W ∩ f ⁻¹' V
  have ho : IsOpen O' := hF.smooth.continuousOn.isOpen_inter_preimage hF.isOpen hQ.metric.isOpen
  have hx : extChartAt I a p ∈ O' := by
    refine ⟨hF.mem,?_⟩
    rw [mem_preimage,hF.agrees p hp hF.mem]
    exact hQ.mem
  let D := fderiv ℝ f
  let b := finBasis ℝ E
  let u := fun y => Q (f y) (D y (b i)) (D y (b k))
  have hd : ContDiffOn ℝ ∞ D O' :=
    (hF.smooth.fderiv_of_isOpen hF.isOpen (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).mono inter_subset_left
  have hgf : ContDiffOn ℝ ∞ (Q ∘ f) O' :=
    hQ.metric.smooth.comp (hF.smooth.mono inter_subset_left) inter_subset_right
  have hu : ContDiffOn ℝ ∞ u O' :=
    (hgf.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply (hd.clm_apply contDiffOn_const)
  refine ⟨O' ∩ V₀,u,ho.inter hV₀,⟨hx,hm₀⟩,hu.mono inter_subset_left,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (extChartAt I a).surjOn hy.1
  have hw := hy.2.1.1
  have hz' := hF.mapsTo z hz hw
  have hv : extChartAt J (j p) (j z) ∈ V := by
    rw [← hF.agrees z hz hw]
    exact hy.2.1.2
  have hzO := hc₀ z hz hy.2.2
  have hD (r : E) : D (extChartAt I a z) r =
      chartD J (j p) (j z) (mfderiv I J j z ((chartD I a z).inverse r)) := by
    have h := hF.deriv hz hw (hj z hzO) ((chartD I a z).inverse r)
    rw [(chartD_invertible I hz).self_apply_inverse] at h
    exact h
  unfold u
  dsimp only
  rw [hF.agrees z hz hw,hD,hD,hQ.eval hz' hv,chartMetric_apply,(extChartAt I a).left_inv hz]
  exact (DFunLike.congr_fun (DFunLike.congr_fun (hG z hzO) ((chartD I a z).inverse (b i)))
    ((chartD I a z).inverse (b k))).symm

end Local

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] {I : ModelWithCorners ℝ E H}
    {J K : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × N → M}

/-- The window map `(v,p) ↦ F(v-σ,p)`. -/
def win (K : Time.Domain) (F : ℝ × N → M) (σ : ℝ) (z : K × N) : M := F (z.1.val-σ,z.2)

/-- Translated real time and a label chart. -/
private def coordinates (χ : OpenPartialHomeomorph N X) (σ : ℝ) (q : K × N) : ℝ × X :=
  (q.1.val-σ,χ q.2)

variable [IsManifold S₃ ∞ N] {σ : ℝ} {z : K × N} {χ : OpenPartialHomeomorph N X}

omit [IsManifold S₃ ∞ N] in
private theorem coordinates_deriv (hχ : χ ∈ maximalAtlas S₃ ∞ N) (hq : z.2 ∈ χ.source) :
    HasMFDerivAt model 𝓘(ℝ,ℝ × X) (coordinates χ σ) z
      (((dv z.1).comp (.fst ℝ (TangentSpace halfModel z.1) (TangentSpace S₃ z.2))).prod
        ((differential hχ hq : TangentSpace S₃ z.2 →L[ℝ] X).comp
          (.snd ℝ (TangentSpace halfModel z.1) (TangentSpace S₃ z.2)))) := by
  have h₀ := ((val_smooth (J := K)).mdifferentiable (by simp) z.1).hasMFDerivAt
  have h₁ : HasMFDerivAt halfModel 𝓘(ℝ,ℝ) (fun v : K => v.val-σ) z.1 (dv z.1) :=
    (h₀.sub (hasMFDerivAt_const σ z.1)).congr_mfderiv (sub_zero _)
  have h₂ := ((contMDiffAt_of_mem_maximalAtlas hχ hq).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁' := h₁.comp z (hasMFDerivAt_fst (I' := S₃) z)
  have h₂' := h₂.comp z (hasMFDerivAt_snd (I := halfModel) z)
  exact ⟨h₁'.1.prodMk h₂'.1,h₁'.2.prodMk h₂'.2⟩

omit [IsManifold S₃ ∞ N] in
private theorem coordinates_smooth (hχ : χ ∈ maximalAtlas S₃ ∞ N) (hq : z.2 ∈ χ.source) :
    ContMDiffAt model 𝓘(ℝ,ℝ × X) ∞ (coordinates χ σ) z :=
  (((val_smooth (J := K) z.1).sub contMDiffAt_const).comp z contMDiffAt_fst).prodMk_space
    ((contMDiffAt_of_mem_maximalAtlas hχ hq).comp z contMDiffAt_snd)

variable (hP : NormalLapse.Product (V := X) I g J t F)
    (hz : ∀ᶠ w : K × N in 𝓝 z, w.1.val-σ ∈ J.carrier)

omit [FiniteDimensional ℝ E] [IsManifold S₃ ∞ N] in
include hz in
private theorem chart_eventually (hχ : χ ∈ maximalAtlas S₃ ∞ N) (hq : z.2 ∈ χ.source) {a : M}
    (R : NormalLapse.Rep I J F χ a) (hR : (z.1.val-σ,χ z.2) ∈ R.D) :
    extChartAt I a ∘ win K F σ =ᶠ[𝓝 z] R.f ∘ coordinates χ σ := by
  filter_upwards [hz,
    (coordinates_smooth hχ hq).continuousAt.preimage_mem_nhds (R.isOpen.mem_nhds hR),
    continuous_snd.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hq)] with w hw hU hs
  exact (R.agrees _ hw _ hs hU).symm

omit [ChartedSpace X N] [IsManifold S₃ ∞ N] in
include hz in
theorem win_continuous (hF : Topology.IsEmbedding (fun q : J × N => F (q.1,q.2))) :
    ContinuousAt (win K F σ) z := by
  have hc : ContinuousOn F (J.carrier ×ˢ univ) := by
    rw [continuousOn_iff_continuous_restrict]
    exact hF.continuous.comp (f := fun q : ↥(J.carrier ×ˢ (univ : Set N)) =>
      ((⟨q.val.1,q.property.1⟩ : J),q.val.2))
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _ |>.prodMk
        (continuous_snd.comp continuous_subtype_val))
  have hm : (z.1.val-σ,z.2) ∈ J.carrier ×ˢ (univ : Set N) := ⟨hz.self_of_nhds,mem_univ _⟩
  have ht : Tendsto (fun w : K × N => (w.1.val-σ,w.2)) (𝓝 z)
      (𝓝[J.carrier ×ˢ univ] (z.1.val-σ,z.2)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(((continuous_subtype_val.comp continuous_fst).sub
      continuous_const).prodMk continuous_snd).continuousAt,hz.mono fun w hw => ⟨hw,mem_univ _⟩⟩
  exact (hc _ hm).tendsto.comp ht

include hP hz

/-- Open local extensions of a window map in the given charts. -/
theorem win_representative {a : K × N} {b : M} (ha : z ∈ (extChartAt model a).source)
    (hb : win K F σ z ∈ (extChartAt I b).source) :
    ∃ f U, ChartRepresentative model I (win K F σ) a b z f U := by
  obtain ⟨V,hV,hm,hc⟩ := exists_chart_nhds ha hz
  have ha' := (chart_source a z).mp ha
  have hs (w : K × N) (hw : w ∈ (extChartAt model a).source) : w.2 ∈ (chartAt X a.2).source := by
    simpa only [extChartAt_source] using ((chart_source a w).mp hw).2
  obtain ⟨R,hR⟩ := hP.chart (chartAt X a.2) (chart_mem_maximalAtlas _) (z.1.val-σ)
    hz.self_of_nhds z.2 (hs z ha) b hb
  let C := K.preferred a.1
  let Θ : ℝ × X → ℝ × X := fun y => (C.out y.1-σ,y.2)
  have hΘ : ContDiff ℝ ∞ Θ :=
    ((C.out_smooth.comp contDiff_fst).sub contDiff_const).prodMk contDiff_snd
  have he (w : K × N) (hw : w ∈ (extChartAt model a).source) :
      Θ (extChartAt model a w) = (w.1.val-σ,chartAt X a.2 w.2) := by
    rw [chart_apply]
    exact Prod.ext (congrArg (· - σ) (ShiftedMetric.out_chart ((chart_source a w).mp hw).1)) rfl
  refine ⟨R.f ∘ Θ,Θ ⁻¹' R.D ∩ V,(R.isOpen.preimage hΘ.continuous).inter hV,⟨?_,hm⟩,
    R.smooth.comp hΘ.contDiffOn fun _ hy => hy.1,fun w hw hU => ?_,fun w hw hU => ?_⟩
  · rw [mem_preimage,he z ha]
    exact hR
  · have h₁ := hU.1
    rw [mem_preimage,he w hw] at h₁
    exact R.maps _ (hc w hw hU.2) _ (hs w hw) h₁
  · have h₁ := hU.1
    rw [mem_preimage,he w hw] at h₁
    rw [Function.comp_apply,he w hw]
    exact R.agrees _ (hc w hw hU.2) _ (hs w hw) h₁

theorem win_smooth : ContMDiffAt model I ∞ (win K F σ) z := by
  have hχ : chartAt X z.2 ∈ maximalAtlas S₃ ∞ N := chart_mem_maximalAtlas _
  obtain ⟨R,hR⟩ := hP.chart _ hχ (z.1.val-σ) hz.self_of_nhds z.2 (mem_chart_source _ _)
    (win K F σ z) (mem_extChartAt_source _)
  refine contMDiffAt_iff_target.mpr ⟨win_continuous hz hP.embedding,?_⟩
  exact (((R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).contMDiffAt).comp z
    (coordinates_smooth hχ (mem_chart_source _ _))).congr_of_eventuallyEq
      (chart_eventually hz hχ (mem_chart_source _ _) R hR)

variable [IsManifold I ∞ M]

omit hz in
/-- The representative of a normal product in real time and a label chart. -/
private theorem rep_split (hχ : χ ∈ maximalAtlas S₃ ∞ N) {s : ℝ} {x : N} (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) {a : M} (R : NormalLapse.Rep I J F χ a) (hR : (s,χ x) ∈ R.D)
    (c : ℝ) (u : TangentSpace S₃ x) :
    fderiv ℝ R.f (s,χ x) (c,differential hχ hx u) = chartD I a (leaf F s x)
      (c • normalVelocity I g t (leaf F s x) + mfderiv S₃ I (leaf F s) x u) := by
  rw [NormalFoliation.split (c,differential hχ hx u),map_add,map_smul,R.time_deriv hP hs hx hR,
    R.space_deriv hP hχ hs hx hR,ContinuousLinearEquiv.symm_apply_apply]
  have h₁ := map_add (chartD I a (leaf F s x)) (c • normalVelocity I g t (leaf F s x))
    (mfderiv S₃ I (leaf F s) x u)
  rw [map_smul (chartD I a (leaf F s x)) c (normalVelocity I g t (leaf F s x))] at h₁
  exact h₁.symm

/-- The differential of a window map. The time component is measured by real time. -/
theorem win_deriv (c : TangentSpace halfModel z.1) (u : TangentSpace S₃ z.2) :
    mfderiv model I (win K F σ) z (c,u) =
      dv z.1 c • normalVelocity I g t (leaf F (z.1.val-σ) z.2) +
        mfderiv S₃ I (leaf F (z.1.val-σ)) z.2 u := by
  have hχ : chartAt X z.2 ∈ maximalAtlas S₃ ∞ N := chart_mem_maximalAtlas _
  have hq : z.2 ∈ (chartAt X z.2).source := mem_chart_source _ _
  have hJ : z.1.val-σ ∈ J.carrier := hz.self_of_nhds
  have ha : win K F σ z ∈ (extChartAt I (win K F σ z)).source := mem_extChartAt_source _
  obtain ⟨R,hR⟩ := hP.chart _ hχ (z.1.val-σ) hJ z.2 hq (win K F σ z) ha
  apply (chartD_invertible I ha).injective
  have h₁ : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I (win K F σ z)) (win K F σ z) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have h₂ := (win_smooth hP hz).mdifferentiableAt (by simp)
  have h₃ : MDifferentiableAt 𝓘(ℝ,ℝ × X) 𝓘(ℝ,E) R.f (coordinates (chartAt X z.2) σ z) :=
    ((R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).differentiableAt (by simp)).mdifferentiableAt
  have h₄ := coordinates_deriv (K := K) (σ := σ) (z := z) hχ hq
  have he := (chart_eventually hz hχ hq R hR).mfderiv_eq (I := model) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp z h₁ h₂,mfderiv_comp z h₃ h₄.mdifferentiableAt,h₄.mfderiv,
    mfderiv_eq_fderiv] at he
  exact (DFunLike.congr_fun he (c,u)).trans (rep_split hP hχ hJ hq R hR (dv z.1 c) u)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S₃ ∞ N] [ChartedSpace X N]
  [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M] hP hz in
private theorem invertible_of_finrank [FiniteDimensional ℝ E] {L : ℝ × X →L[ℝ] E}
    (h : Function.Injective L) (hd : finrank ℝ (ℝ × X) = finrank ℝ E) : L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap h hd).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

theorem win_invertible : (mfderiv model I (win K F σ) z).IsInvertible := by
  have hχ : chartAt X z.2 ∈ maximalAtlas S₃ ∞ N := chart_mem_maximalAtlas _
  have hq : z.2 ∈ (chartAt X z.2).source := mem_chart_source _ _
  have hJ : z.1.val-σ ∈ J.carrier := hz.self_of_nhds
  have ha : win K F σ z ∈ (extChartAt I (win K F σ z)).source := mem_extChartAt_source _
  obtain ⟨R,hR⟩ := hP.chart _ hχ (z.1.val-σ) hJ z.2 hq (win K F σ z) ha
  have hinj : Function.Injective (mfderiv model I (win K F σ) z) := by
    rintro ⟨c,u⟩ ⟨c',u'⟩ h
    have hi := (R.invertible (z.1.val-σ,chartAt X z.2 z.2)
      ⟨⟨hJ,(chartAt X z.2).map_source hq⟩,hR⟩).injective
    rw [win_deriv hP hz,win_deriv hP hz] at h
    have he := hi ((rep_split hP hχ hJ hq R hR (dv z.1 c) u).trans ((congrArg _ h).trans
      (rep_split hP hχ hJ hq R hR (dv z.1 c') u').symm))
    exact Prod.ext ((dv_invertible z.1).injective (congrArg Prod.fst he))
      ((differential hχ hq).injective (congrArg Prod.snd he))
  refine invertible_of_finrank (E := E) hinj ?_
  rw [hP.dimension,finrank_prod,finrank_self,finrank_euclideanSpace_fin]

/-- The metric pulled back by a window map is block diagonal. -/
theorem win_metric (c c' : TangentSpace halfModel z.1) (u u' : TangentSpace S₃ z.2) :
    inducedField model I (win K F σ) g z (c,u) (c',u') =
      -(lapse I g t (win K F σ z))^2 * (dv z.1 c * dv z.1 c') +
        inducedField S₃ I (leaf F (z.1.val-σ)) g z.2 u u' := by
  have hs : z.1.val-σ ∈ J.carrier := hz.self_of_nhds
  let s := z.1.val-σ
  have ho (w : TangentSpace S₃ z.2) :
      g (leaf F s z.2) (normalVelocity I g t (leaf F s z.2))
        (mfderiv S₃ I (leaf F s) z.2 w) = 0 := by
    have hdt := level_tangent_in_kernel hP.clock
      ((hP.leaf_smooth hs).mdifferentiable (by simp) z.2) (hP.level s hs) w
    rw [normalVelocity,map_smul (g _),smul_apply]
    exact (congrArg (_ • ·) (hP.metric.toSmoothMetric.normal_orthogonal hdt)).trans (smul_zero _)
  have ho' (w : TangentSpace S₃ z.2) :
      g (leaf F s z.2) (mfderiv S₃ I (leaf F s) z.2 w)
        (normalVelocity I g t (leaf F s z.2)) = 0 :=
    (hP.metric.toSmoothMetric.symm _ _ _).trans (ho w)
  have hn : g (leaf F s z.2) (normalVelocity I g t (leaf F s z.2))
      (normalVelocity I g t (leaf F s z.2)) = -(lapse I g t (leaf F s z.2))^2 := by
    rw [normalVelocity,map_smul (g _),smul_apply,map_smul,normal_unit (hP.timelike _),
      smul_eq_mul,smul_eq_mul]
    ring
  change g (win K F σ z) (mfderiv model I (win K F σ) z (c,u))
    (mfderiv model I (win K F σ) z (c',u')) = _
  rw [win_deriv hP hz,win_deriv hP hz]
  change g (leaf F s z.2)
      (dv z.1 c • normalVelocity I g t (leaf F s z.2) + mfderiv S₃ I (leaf F s) z.2 u)
      (dv z.1 c' • normalVelocity I g t (leaf F s z.2) + mfderiv S₃ I (leaf F s) z.2 u') =
    -(lapse I g t (leaf F s z.2))^2 * (dv z.1 c * dv z.1 c') +
      g (leaf F s z.2) (mfderiv S₃ I (leaf F s) z.2 u) (mfderiv S₃ I (leaf F s) z.2 u')
  simp only [map_add,map_smul,add_apply,smul_apply,ho,ho',hn,smul_eq_mul]
  ring

end Curvature.Terminal.Collar
