import Curvature.Geometry.LocalInverse
import Curvature.Geometry.Temporal.Basic
import Curvature.Geometry.Time.Ends

/-!
# Flat charts at the levels of a C¹ clock

Step 1 of `st:coarea:slab-divergence`. The clock is only C¹, but every
level is a smooth embedded hypersurface. The map `(z,y) ↦ f(y) + z e`,
with `f` the level in the two charts and `e` transversal, is therefore a
smooth local coordinate system in which the level is `z = 0`. At a face of
the manifold the model range meets both sides of `z = 0` in all or nothing,
since its frontier is contained in the face.
-/

open Filter Metric Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Coarea.TemporalSlab

open Harmonic (X)
open Temporal (FlatChart Model)

local notation "S" => 𝓘(ℝ,X)

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A hypersurface patch extended in a transversal direction. -/
private theorem hypersurface_chart (hd : finrank ℝ E = 4) {f : X → E} {D : Set X} (ho : IsOpen D)
    {y₀ : X} (hy : y₀ ∈ D) (hf : ContDiffOn ℝ ∞ f D) (hi : Function.Injective (fderiv ℝ f y₀)) :
    ∃ Ψ : OpenPartialHomeomorph Model E, ((0:ℝ),y₀) ∈ Ψ.source ∧ (∀ w ∈ Ψ.source, w.2 ∈ D) ∧
      (∀ y, Ψ (0,y) = f y) ∧ ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target := by
  let L := fderiv ℝ f y₀
  have hr : finrank ℝ (LinearMap.range L.toLinearMap) = 3 := by
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Harmonic.X]
  have hn : LinearMap.range L.toLinearMap ≠ ⊤ := fun h => by
    rw [h,finrank_top,hd] at hr
    omega
  obtain ⟨e,-,he⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  let Φ : Model → E := fun w => f w.2 + w.1 • e
  have hΦ : ContDiffOn ℝ ∞ Φ (Prod.snd ⁻¹' D) :=
    (hf.comp contDiff_snd.contDiffOn fun _ hw => hw).add
      (contDiff_fst.smul contDiff_const).contDiffOn
  have hdf : HasFDerivAt f L y₀ :=
    ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt Φ (L.comp (ContinuousLinearMap.snd ℝ ℝ X) +
      (ContinuousLinearMap.fst ℝ ℝ X).smulRight e) ((0:ℝ),y₀) := by
    refine HasFDerivAt.add (HasFDerivAt.comp (x := ((0:ℝ),y₀)) (g := f) (f := Prod.snd)
      (g' := L) hdf hasFDerivAt_snd) ?_
    exact ((ContinuousLinearMap.fst ℝ ℝ X).smulRight e).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ Φ ((0:ℝ),y₀)) := by
    rw [hD.fderiv]
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    have hw' : L w.2 + w.1 • e = 0 := hw
    have h₁ : w.1 = 0 := by
      by_contra h
      refine he ⟨-(w.1⁻¹ • w.2),?_⟩
      change L (-(w.1⁻¹ • w.2)) = e
      rw [map_neg,map_smul,eq_neg_of_add_eq_zero_left hw',smul_neg,neg_neg,inv_smul_smul₀ h]
    rw [h₁,zero_smul,add_zero] at hw'
    exact Prod.ext h₁ (hi (hw'.trans (map_zero L).symm))
  have hfin : finrank ℝ Model = finrank ℝ E := by
    rw [hd,finrank_prod,finrank_self]
    simp [Harmonic.X]
  let A := LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ Φ ((0:ℝ),y₀)).toLinearMap hinj hfin
  obtain ⟨Ψ,hΨ,hs,hsub,h₁,h₂⟩ := smoothLocalInverse_of_linearEquiv (L := A)
    (ho.preimage continuous_snd) (show ((0:ℝ),y₀) ∈ Prod.snd ⁻¹' D from hy) hΦ (by simp) rfl
  refine ⟨Ψ,hs,hsub,fun y => ?_,h₁,h₂⟩
  rw [hΨ]
  change f y + (0:ℝ) • e = f y
  rw [zero_smul,add_zero]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If the frontier of a regular closed set lies in the flattened level,
then the set is one closed side of the level near a frontier point. -/
private theorem one_side {A : Set E} (hA : IsClosed A) (hc : A ⊆ closure (_root_.interior A))
    (Ψ : OpenPartialHomeomorph Model E) {y₀ : X} {δ : ℝ} (hδ : 0 < δ)
    (hB : ball ((0:ℝ),y₀) δ ⊆ Ψ.source) (hp : Ψ (0,y₀) ∈ frontier A)
    (hz : ∀ w ∈ ball ((0:ℝ),y₀) δ, w.1 = 0 → Ψ w ∈ A)
    (hf : ∀ w ∈ ball ((0:ℝ),y₀) δ, Ψ w ∈ frontier A → w.1 = 0) :
    ∃ σ : ℝˣ, σ * σ = 1 ∧ ∀ w ∈ ball ((0:ℝ),y₀) δ, Ψ w ∈ A ↔ 0 ≤ (σ:ℝ) * w.1 := by
  let B := ball ((0:ℝ),y₀) δ
  have hm : ((0:ℝ),y₀) ∈ B := mem_ball_self hδ
  have hside (s : ℝ) : (∀ w ∈ B, 0 < s * w.1 → Ψ w ∈ A) ∨ ∀ w ∈ B, 0 < s * w.1 → Ψ w ∉ A := by
    let D := B ∩ {w : Model | 0 < s * w.1}
    have hD : IsPreconnected (Ψ '' D) := by
      refine IsPreconnected.image ?_ _ (Ψ.continuousOn.mono (inter_subset_left.trans hB))
      refine ((convex_ball _ _).inter ?_).isPreconnected
      exact (convex_Ioi (0:ℝ)).linear_preimage (s • LinearMap.fst ℝ ℝ X)
    have hu : Ψ '' D ⊆ _root_.interior A ∪ Aᶜ := by
      rintro _ ⟨w,hw,rfl⟩
      by_cases h : Ψ w ∈ A
      · refine .inl (by_contra fun hn => ?_)
        have hw₀ := hf w hw.1 (hA.frontier_eq ▸ ⟨h,hn⟩)
        have : (0:ℝ) < s * w.1 := hw.2
        rw [hw₀,mul_zero] at this
        exact this.false
      · exact .inr h
    rcases IsPreconnected.subset_or_subset isOpen_interior hA.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hu hD with h|h
    · exact .inl fun w hw hs => interior_subset (h ⟨w,⟨hw,hs⟩,rfl⟩)
    · exact .inr fun w hw hs => h ⟨w,⟨hw,hs⟩,rfl⟩
  have ho : Ψ '' B ∈ 𝓝 (Ψ (0,y₀)) :=
    (Ψ.isOpen_image_of_subset_source isOpen_ball hB).mem_nhds ⟨_,hm,rfl⟩
  have hin (h₁ : ∀ w ∈ B, 0 < 1 * w.1 → Ψ w ∈ A) (h₂ : ∀ w ∈ B, 0 < -1 * w.1 → Ψ w ∈ A) :
      False := by
    refine hp.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset ho ?_))
    rintro _ ⟨w,hw,rfl⟩
    rcases lt_trichotomy w.1 0 with h|h|h
    · exact h₂ w hw (by linarith)
    · exact hz w hw h
    · exact h₁ w hw (by linarith)
  have hout (h₁ : ∀ w ∈ B, 0 < 1 * w.1 → Ψ w ∉ A) (h₂ : ∀ w ∈ B, 0 < -1 * w.1 → Ψ w ∉ A) :
      False := by
    obtain ⟨_,⟨w,hw,rfl⟩,hv⟩ := mem_closure_iff_nhds.mp (hc (hA.frontier_subset hp)) _ ho
    have hw₀ : w.1 = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h|h
      · exact h₂ w hw (by linarith) (interior_subset hv)
      · exact h₁ w hw (by linarith) (interior_subset hv)
    have hn : ∀ᶠ z in 𝓝 w, z ∈ B ∧ Ψ z ∈ A :=
      (isOpen_ball.eventually_mem hw).and (((Ψ.continuousAt (hB hw)).eventually
        (isOpen_interior.eventually_mem hv)).mono fun _ h => interior_subset h)
    have hl : Tendsto (fun a : ℝ => (a,w.2)) (𝓝[>] 0) (𝓝 w) := by
      have : Tendsto (fun a : ℝ => (a,w.2)) (𝓝 0) (𝓝 ((0:ℝ),w.2)) :=
        (by fun_prop : Continuous fun a : ℝ => (a,w.2)).tendsto 0
      rw [← hw₀] at this
      exact (this.mono_left (hw₀ ▸ nhdsWithin_le_nhds))
    obtain ⟨a,ha,ha'⟩ := ((hl.eventually hn).and self_mem_nhdsWithin).exists
    exact h₁ _ ha.1 (by simpa using ha') ha.2
  have key (σ : ℝˣ) (hσ : (σ:ℝ) = 1 ∨ (σ:ℝ) = -1) (h₁ : ∀ w ∈ B, 0 < (σ:ℝ) * w.1 → Ψ w ∈ A)
      (h₂ : ∀ w ∈ B, 0 < -(σ:ℝ) * w.1 → Ψ w ∉ A) (w : Model) (hw : w ∈ B) :
      Ψ w ∈ A ↔ 0 ≤ (σ:ℝ) * w.1 := by
    refine ⟨fun h => le_of_not_gt fun hn => h₂ w hw (by linarith) h,fun h => ?_⟩
    rcases h.lt_or_eq with h|h
    · exact h₁ w hw h
    · refine hz w hw ?_
      rcases hσ with hσ|hσ <;> rw [hσ] at h <;> linarith
  rcases hside 1 with h₁|h₁ <;> rcases hside (-1) with h₂|h₂
  · exact (hin h₁ h₂).elim
  · exact ⟨1,by simp,key 1 (by simp) (by simpa using h₁) (by simpa using h₂)⟩
  · exact ⟨-1,by simp,key (-1) (by simp) (by simpa using h₂) (by simpa using h₁)⟩
  · exact (hout h₁ h₂).elim

end Linear

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {J : Time.Domain} {t : M → ℝ}

/-- A chart of the model space which flattens the level gives a flat chart. -/
theorem flat_extended (hatlas : HasChartExtensions I I (id : M → M)) {p : M}
    (f : OpenPartialHomeomorph E Model)
    (hp : extChartAt I p p ∈ f.source) (hf : ContDiffOn ℝ ∞ f f.source)
    (hi : ContDiffOn ℝ ∞ f.symm f.target)
    (ht : ∀ y ∈ f.target, f.symm y ∈ (extChartAt I p).target ↔ (t p ∈ J.ends → 0 ≤ y.1))
    (hl : ∀ q ∈ (extChartAt I p).source, extChartAt I p q ∈ f.source →
      (t q = t p ↔ (f (extChartAt I p q)).1 = 0)) :
    ∃ c : FlatChart I J t p, c.e = (extChartAt I p).trans f.toPartialEquiv := by
  let α := extChartAt I p
  let e := α.trans f.toPartialEquiv
  have ha : ContinuousOn α α.source := continuousOn_extChartAt _
  have hb : ContinuousOn α.symm α.target := continuousOn_extChartAt_symm _
  have hm := mem_extChartAt_source (I := I) p
  refine ⟨⟨e,⟨hm,hp⟩,ha.isOpen_inter_preimage (isOpen_extChartAt_source _) f.open_source,
    hf.continuousOn.comp (ha.mono inter_subset_left) inter_subset_right,
    hb.comp (hi.continuousOn.mono inter_subset_left) inter_subset_right,
    f.target,f.open_target,?_,(hl p hm hp).mp rfl,fun _ hq => hl _ hq.1 hq.2,?_,?_⟩,rfl⟩
  · ext y
    exact and_congr_right (ht y)
  · intro q hq z hz
    obtain ⟨φ,W,A⟩ := hatlas q z p hz hq.1
    refine ⟨f ∘ φ,W ∩ φ ⁻¹' f.source,
      A.smooth.continuousOn.isOpen_inter_preimage A.isOpen f.open_source,⟨A.mem,?_⟩,
      hf.comp (A.smooth.mono inter_subset_left) inter_subset_right,fun x hx hw => ?_⟩
    · rw [mem_preimage,A.agrees _ hz A.mem]
      exact hq.2
    · have he := A.agrees x hx hw.1
      refine ⟨⟨A.mapsTo _ hx hw.1,?_⟩,congrArg f he⟩
      change extChartAt I p x ∈ f.source
      rw [show extChartAt I p x = φ _ from he.symm]
      exact hw.2
  · intro q hq z hz
    obtain ⟨φ,W,A⟩ := hatlas q p z hq.1 hz
    refine ⟨φ ∘ f.symm,f.target ∩ f.symm ⁻¹' W,
      hi.continuousOn.isOpen_inter_preimage f.open_target A.isOpen,⟨f.map_source hq.2,?_⟩,
      A.smooth.comp (hi.mono inter_subset_left) inter_subset_right,fun y hy hw => ?_⟩
    · change f.symm (f (α q)) ∈ W
      rw [f.left_inv (show α q ∈ f.source from hq.2)]
      exact A.mem
    · have hx : f.symm y ∈ α.target := hy.2
      have hw' : α (α.symm (f.symm y)) ∈ W := by rw [α.right_inv hx]; exact hw.2
      refine ⟨A.mapsTo _ (α.map_target hx) hw',?_⟩
      exact (congrArg φ (α.right_inv hx).symm).trans (A.agrees _ (α.map_target hx) hw')

/-- Reversal of the transversal coordinate. -/
private def flip (σ : ℝˣ) : Model ≃L[ℝ] Model :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ σ).prodCongr (ContinuousLinearEquiv.refl ℝ X)

private theorem flip_apply (σ : ℝˣ) (w : Model) : flip σ w = (w.1 * σ,w.2) := rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)]
    [∀ r, IsManifold S ∞ (P r)] {j : ∀ r, P r → M}

/-- Every point of every level has a flat chart, whose restriction to the
level is a chart of the given smooth structure of the level. -/
theorem flatten (h : TemporalSlab (V := X) I g J t P j)
    (hatlas : HasChartExtensions I I (id : M → M)) (r : J) (x : P r) :
    ∃ (c : FlatChart I J t (j r x)) (χ : OpenPartialHomeomorph (P r) X),
      χ ∈ maximalAtlas S ∞ (P r) ∧ x ∈ χ.source ∧ χ.source = j r ⁻¹' c.e.source ∧
        ∀ q ∈ χ.source, c.e (j r q) = (0,χ q) := by
  let α := extChartAt I (j r x)
  let κ := chartAt X x
  let D := κ.target ∩ κ.symm ⁻¹' (j r ⁻¹' α.source)
  let f := fun y => α (j r (κ.symm y))
  have hj := (h.smooth r).continuous
  have hx : x ∈ κ.source := mem_chart_source X x
  have hα : j r x ∈ α.source := mem_extChartAt_source _
  have hD : IsOpen D := κ.isOpen_inter_preimage_symm ((isOpen_extChartAt_source _).preimage hj)
  have hxD : κ x ∈ D := ⟨κ.map_source hx,by rw [mem_preimage,κ.left_inv hx]; exact hα⟩
  have h₁ : ContMDiffOn S S ∞ κ.symm κ.target := contMDiffOn_chart_symm
  have h₃ : ContMDiffOn I 𝓘(ℝ,E) ∞ α α.source := by
    change ContMDiffOn I 𝓘(ℝ,E) ∞ (extChartAt I (j r x)) (extChartAt I (j r x)).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hf : ContDiffOn ℝ ∞ f D :=
    contMDiffOn_iff_contDiffOn.mp (h₃.comp (((h.smooth r).comp_contMDiffOn h₁).mono
      inter_subset_left) fun _ hy => hy.2)
  have hi : Function.Injective (fderiv ℝ f (κ x)) := by
    have d₁ : MDifferentiableAt S S κ.symm (κ x) :=
      (h₁.contMDiffAt (κ.open_target.mem_nhds hxD.1)).mdifferentiableAt (by simp)
    have d₂ : MDifferentiableAt S I (j r) (κ.symm (κ x)) := (h.smooth r).mdifferentiable (by simp) _
    have d₃ : MDifferentiableAt I 𝓘(ℝ,E) α (j r (κ.symm (κ x))) :=
      (h₃.contMDiffAt ((isOpen_extChartAt_source _).mem_nhds hxD.2)).mdifferentiableAt (by simp)
    have he : fderiv ℝ f (κ x) = (mfderiv I 𝓘(ℝ,E) α (j r (κ.symm (κ x)))).comp
        ((mfderiv S I (j r) (κ.symm (κ x))).comp (mfderiv S S κ.symm (κ x))) := by
      rw [← mfderiv_comp (κ x) d₂ d₁]
      exact mfderiv_eq_fderiv.symm.trans (mfderiv_comp (κ x) d₃ (d₂.comp _ d₁))
    rw [he]
    refine (isInvertible_mfderiv_extChartAt hxD.2).injective.comp ((h.immersion r _).comp ?_)
    exact (mdifferentiable_chart (I := S) x).symm.mfderiv_injective hxD.1
  obtain ⟨Ψ,hΨ₀,hΨD,hΨf,hΨ,hΨ'⟩ := hypersurface_chart h.dimension hD hxD hf hi
  let N := κ.source ∩ κ ⁻¹' ((fun y => ((0:ℝ),y)) ⁻¹' Ψ.source)
  have hN : IsOpen N := κ.isOpen_inter_preimage (Ψ.open_source.preimage (by fun_prop))
  obtain ⟨O,hO,hON⟩ := (h.embedding r).isInducing.isOpen_iff.mp hN
  let Z := (J.carrier \ _root_.interior J.carrier) \ {r.val}
  let O' := O ∩ t ⁻¹' Zᶜ
  have hO' : IsOpen O' := hO.inter
    ((finite_endpoints J).sdiff.isClosed.isOpen_compl.preimage h.clock.continuous)
  have hpO : j r x ∈ O' :=
    ⟨by change x ∈ j r ⁻¹' O; rw [hON]; exact ⟨hx,hΨ₀⟩,fun hh => hh.2 (h.level r x)⟩
  have hU : ∀ᶠ v in 𝓝[range I] α (j r x), v ∈ α.target ∧ α.symm v ∈ O' := by
    rw [← nhdsWithin_extChartAt_target_eq]
    have hc := (continuousOn_extChartAt_symm (I := I) (j r x)) _ (mem_extChartAt_target (j r x))
    refine eventually_mem_nhdsWithin.and (hc.eventually ?_)
    rw [(extChartAt I (j r x)).left_inv hα]
    exact hO'.eventually_mem hpO
  obtain ⟨U,hUs,hUo,hpU⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hU)
  have hf₀ : Ψ (0,κ x) = α (j r x) := by
    rw [hΨf]
    exact congrArg (fun q => α (j r q)) (κ.left_inv hx)
  -- the level in the straightened coordinates
  have level (w : Model) (hw : w ∈ Ψ.source) (hwU : Ψ w ∈ U) (hwI : Ψ w ∈ range I) :
      t (α.symm (Ψ w)) = r.val ↔ w.1 = 0 := by
    obtain ⟨ht,ho⟩ := hUs hwU hwI
    constructor
    · intro he
      obtain ⟨x',hx'⟩ : α.symm (Ψ w) ∈ range (j r) := by rw [h.levels]; exact he
      have hxN : x' ∈ N := by
        rw [← hON]
        change j r x' ∈ O
        rw [hx']
        exact ho.1
      have he' : Ψ w = Ψ (0,κ x') := by
        rw [hΨf]
        change _ = α (j r (κ.symm (κ x')))
        rw [κ.left_inv hxN.1,hx',α.right_inv ht]
      exact congrArg Prod.fst (Ψ.injOn hw hxN.2 he')
    · intro he
      have hw' : w = (0,w.2) := Prod.ext he rfl
      have hd := hΨD w hw
      rw [hw',hΨf]
      change t (α.symm (α (j r (κ.symm w.2)))) = _
      rw [α.left_inv hd.2]
      exact h.level r _
  have flat (w : Model) (hw : w ∈ Ψ.source) (he : w.1 = 0) : Ψ w ∈ range I := by
    have hw' : w = (0,w.2) := Prod.ext he rfl
    rw [hw',hΨf]
    exact extChartAt_target_subset_range _ (α.map_source (hΨD w hw).2)
  obtain ⟨σ,δ,hσ,hδ,hB,hside⟩ : ∃ (σ : ℝˣ) (δ : ℝ), σ * σ = 1 ∧ 0 < δ ∧
      ball ((0:ℝ),κ x) δ ⊆ Ψ.source ∩ Ψ ⁻¹' U ∧
      ∀ w ∈ ball ((0:ℝ),κ x) δ, Ψ w ∈ range I ↔ (r.val ∈ J.ends → 0 ≤ (σ:ℝ) * w.1) := by
    have hb : I.IsInteriorPoint (j r x) ↔ r.val ∉ J.ends := by
      rw [h.interior,h.level]
      exact (J.interior_iff r).trans (by
        rw [J.ends_iff,not_or,J.mem_lowerEnd_iff,J.mem_upperEnd_iff])
    by_cases hr : r.val ∈ J.ends
    · have ho := Ψ.continuousOn.isOpen_inter_preimage Ψ.open_source hUo
      obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ⟨hΨ₀,by
        rw [mem_preimage,hf₀]; exact hpU⟩)
      have hp : Ψ (0,κ x) ∈ frontier (range I) := by
        rw [hf₀,I.isClosed_range.frontier_eq]
        exact ⟨mem_range_self _,fun hh => hb.mp hh hr⟩
      obtain ⟨σ,hσ,hs⟩ := one_side I.isClosed_range I.range_subset_closure_interior Ψ hδ
        (hB.trans inter_subset_left) hp (fun w hw => flat w (hB hw).1) fun w hw hfr => by
          have hwI := I.isClosed_range.frontier_subset hfr
          obtain ⟨ht,ho⟩ := hUs (hB hw).2 hwI
          have hq : α.symm (Ψ w) ∈ α.source := α.map_target ht
          have hn : ¬I.IsInteriorPoint (α.symm (Ψ w)) := by
            rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H (j r x))
              (by rwa [extChartAt_source] at hq)]
            change α (α.symm (Ψ w)) ∉ _root_.interior α.target
            rw [α.right_inv ht]
            exact fun hh => hfr.2 (interior_mono (extChartAt_target_subset_range _) hh)
          refine (level w (hB hw).1 (hB hw).2 hwI).mp (by_contra fun hne => ho.2 ?_)
          exact ⟨⟨h.values _,fun hh => hn ((h.interior _).mpr hh)⟩,hne⟩
      exact ⟨σ,δ,hσ,hδ,hB,fun w hw => by rw [hs w hw,imp_iff_right hr]⟩
    · have ho := Ψ.continuousOn.isOpen_inter_preimage Ψ.open_source
        (hUo.inter (isOpen_interior (s := range I)))
      obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ⟨hΨ₀,by
        rw [mem_preimage,hf₀]; exact ⟨hpU,hb.mpr hr⟩⟩)
      exact ⟨1,δ,one_mul 1,hδ,fun w hw => ⟨(hB hw).1,(hB hw).2.1⟩,
        fun w hw => iff_of_true (interior_subset (hB hw).2.2) fun h' => (hr h').elim⟩
  let B := ball ((0:ℝ),κ x) δ
  let ψ := Ψ.restrOpen B isOpen_ball
  let F := ψ.symm.trans (flip σ).toHomeomorph.toOpenPartialHomeomorph
  have hFs (v : E) : v ∈ F.source ↔ v ∈ Ψ.target ∧ Ψ.symm v ∈ B := by
    change (v ∈ Ψ.target ∧ Ψ.symm v ∈ B) ∧ True ↔ _
    rw [and_true]
  have hFt (y : Model) (hy : y ∈ F.target) :
      (flip σ).symm y ∈ Ψ.source ∧ (flip σ).symm y ∈ B := hy.2
  have hσ' (y : Model) : (σ:ℝ) * ((flip σ).symm y).1 = y.1 := by
    have he := congrArg Prod.fst ((flip σ).apply_symm_apply y)
    rw [flip_apply] at he
    rw [mul_comm]
    exact he
  have hF₀ : α (j r x) ∈ F.source := by
    refine (hFs _).mpr ?_
    rw [← hf₀,Ψ.left_inv hΨ₀]
    exact ⟨Ψ.map_source hΨ₀,mem_ball_self hδ⟩
  have hF₁ : ContDiffOn ℝ ∞ F F.source :=
    (flip σ).contDiff.comp_contDiffOn (hΨ'.mono fun v hv => ((hFs v).mp hv).1)
  have hF₂ : ContDiffOn ℝ ∞ F.symm F.target :=
    hΨ.comp (flip σ).symm.contDiff.contDiffOn fun y hy => (hFt y hy).1
  have hF₃ (y : Model) (hy : y ∈ F.target) :
      F.symm y ∈ α.target ↔ (t (j r x) ∈ J.ends → 0 ≤ y.1) := by
    obtain ⟨h₁,h₂⟩ := hFt y hy
    change Ψ ((flip σ).symm y) ∈ α.target ↔ _
    rw [h.level r x,← hσ' y,← hside _ h₂]
    exact ⟨fun h' => extChartAt_target_subset_range _ h',fun h' => (hUs (hB h₂).2 h').1⟩
  have hF₄ (q : M) (hq : q ∈ α.source) (hq' : α q ∈ F.source) :
      t q = t (j r x) ↔ (F (α q)).1 = 0 := by
    obtain ⟨h₁,h₂⟩ := (hFs _).mp hq'
    have he : Ψ (Ψ.symm (α q)) = α q := Ψ.right_inv h₁
    have hl := level _ (hB h₂).1 (hB h₂).2 (by
      rw [he]
      exact extChartAt_target_subset_range _ (α.map_source hq))
    rw [he,α.left_inv hq] at hl
    rw [h.level r x,hl]
    change _ ↔ (Ψ.symm (α q)).1 * (σ:ℝ) = 0
    rw [mul_eq_zero,or_iff_left σ.ne_zero]
  obtain ⟨c,hc⟩ := flat_extended (J := J) (t := t) hatlas F hF₀ hF₁ hF₂ hF₃ hF₄
  have hs : IsOpen (j r ⁻¹' c.e.source) := c.open_source.preimage hj
  have hsub (q : P r) (hq : j r q ∈ c.e.source) : q ∈ N := by
    rw [hc] at hq
    have hq₁ : j r q ∈ α.source := hq.1
    have hq₂ : α (j r q) ∈ F.source := hq.2
    obtain ⟨h₁,h₂⟩ := (hFs _).mp hq₂
    have hu := (hB h₂).2
    rw [mem_preimage,Ψ.right_inv h₁] at hu
    have ho := (hUs hu (extChartAt_target_subset_range _ (α.map_source hq₁))).2
    rw [α.left_inv hq₁] at ho
    rw [← hON]
    exact ho.1
  refine ⟨c,κ.restr (j r ⁻¹' c.e.source),
    restr_mem_maximalAtlas (contDiffGroupoid ∞ S) (chart_mem_maximalAtlas x) hs,?_,?_,?_⟩
  · rw [κ.restr_source' _ hs]
    exact ⟨hx,c.mem⟩
  · rw [κ.restr_source' _ hs]
    exact inter_eq_right.mpr fun q hq => (hsub q hq).1
  · intro q hq
    rw [κ.restr_source' _ hs] at hq
    have hqN := hsub q hq.2
    rw [hc]
    change flip σ (Ψ.symm (α (j r q))) = (0,κ q)
    have he : α (j r q) = Ψ (0,κ q) := by
      rw [hΨf]
      exact congrArg (fun z => α (j r z)) (κ.left_inv hqN.1).symm
    rw [he,Ψ.left_inv hqN.2,flip_apply,zero_mul]

end Curvature.Coarea.TemporalSlab
