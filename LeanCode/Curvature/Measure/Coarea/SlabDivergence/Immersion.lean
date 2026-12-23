import Curvature.Measure.Coarea.SlabDivergence.Maps

/-!
# The connection of an immersed manifold on C¹ tangent fields

Let `φ : N → M` be smooth and let `φ^*g` be nondegenerate. A C¹ field `Y` on
`M` that is tangent to `φ` restricts to a C¹ field `Z` on `N`, and
`g(D_{dφ u} Y, dφ w) = φ^*g(∇_u Z, w)`. The image may lie in the boundary of
`M`. This gives the spatial divergence in `sc:coarea:adjoints` for fields of
class C¹.
-/

open Filter Set Manifold Module IsManifold
open scoped Topology Manifold ContDiff
noncomputable section

namespace Curvature.Coarea

open Chart

section Coordinates

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : E → Form E} {K : F → Form F} {U : Set E} {D : Set F} {f : F → E} {y : F}

/-- The tangential part of the second derivative of an isometric immersion. -/
theorem immersion_christoffel (hG : IsMetricOn G U) (hK : IsMetricOn K D) (hy : y ∈ D)
    (hf : ContDiffAt ℝ ∞ f y) (hU : f y ∈ U) (hi : ∀ᶠ x in 𝓝 y, ∀ v w,
      K x v w = G (f x) (fderiv ℝ f x v) (fderiv ℝ f x w)) (u v w : F) :
    G (f y) (fderiv ℝ (fderiv ℝ f) y u v + christoffel G (f y) (fderiv ℝ f y u)
      (fderiv ℝ f y v)) (fderiv ℝ f y w) = K y (christoffel K y u v) w := by
  let S (u v w : F) := G (f y) (fderiv ℝ (fderiv ℝ f) y u v +
    christoffel G (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) (fderiv ℝ f y w)
  have hf₁ : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiableAt (by simp)).hasFDerivAt
  have hf₂ : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsym (u v : F) : fderiv ℝ (fderiv ℝ f) y u v = fderiv ℝ (fderiv ℝ f) y v u :=
    (hf.isSymmSndFDerivAt (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) u v
  have hS (u v w : F) : S u v w = S v u w := by
    change G (f y) (_ + _) _ = G (f y) (_ + _) _
    rw [hsym u v,hG.christoffel_symm hU (fderiv ℝ f y u)]
  have hG₁ := ((hG.smooth.contDiffAt (hG.isOpen.mem_nhds hU)).differentiableAt
    (by simp)).hasFDerivAt.comp y hf₁
  have hK₁ := ((hK.smooth.contDiffAt (hK.isOpen.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt
  have hd (u v w : F) : fderiv ℝ K y u v w = S u v w + S u w v := by
    have h₁ := (hK₁.clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)
    have h₂ := (hG₁.clm_apply (hf₂.clm_apply (hasFDerivAt_const v y))).clm_apply
      (hf₂.clm_apply (hasFDerivAt_const w y))
    have h₃ := h₁.unique (h₂.congr_of_eventuallyEq (hi.mono fun x hx => hx v w))
    have h₄ := DFunLike.congr_fun h₃ u
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,
      map_zero,zero_add,Function.comp_apply,hG.compatible hU] at h₄
    refine h₄.trans ?_
    change _ = G (f y) (_ + _) _ + G (f y) (_ + _) _
    rw [hG.symm (f y) hU (fderiv ℝ (fderiv ℝ f) y u w + _),map_add,map_add,add_apply]
    ring
  rw [hK.christoffel_lower hy,hd,hd,hd,hS v u w,hS w u v,hS w v u]
  change S u v w = _
  ring

/-- The induced connection along an immersion, for differentiable tangent fields. -/
theorem immersion_connection (hG : IsMetricOn G U) (hK : IsMetricOn K D) (hy : y ∈ D)
    (hf : ContDiffAt ℝ ∞ f y) (hU : f y ∈ U) (hi : ∀ᶠ x in 𝓝 y, ∀ v w,
      K x v w = G (f x) (fderiv ℝ f x v) (fderiv ℝ f x w)) {Y : E → E} {Z : F → F}
    (hY : DifferentiableAt ℝ Y (f y)) (hZ : DifferentiableAt ℝ Z y)
    (hr : ∀ᶠ x in 𝓝 y, fderiv ℝ f x (Z x) = Y (f x)) (u w : F) :
    G (f y) (fderiv ℝ Y (f y) (fderiv ℝ f y u) + christoffel G (f y) (fderiv ℝ f y u) (Y (f y)))
      (fderiv ℝ f y w) = K y (fderiv ℝ Z y u + christoffel K y u (Z y)) w := by
  have hf₁ : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiableAt (by simp)).hasFDerivAt
  have hf₂ : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := hY.hasFDerivAt.comp y hf₁
  have h₂ := (hf₂.clm_apply hZ.hasFDerivAt).congr_of_eventuallyEq (hr.mono fun x hx => hx.symm)
  have h₃ := DFunLike.congr_fun (h₁.unique h₂) u
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply] at h₃
  rw [h₃,← hr.self_of_nhds,add_assoc,map_add,add_apply,
    immersion_christoffel hG hK hy hf hU hi,map_add (K y),add_apply,← hi.self_of_nhds]

end Coordinates

section Manifold

variable {E H M F N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] {φ : N → M}
    {g : BilinearField I M}

local notation "S" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- An immersed manifold in charts: the map is smooth and its derivative represents `dφ`. -/
theorem immersion_chart (hφ : ContMDiff S I ∞ φ) (a : N) (b : M) :
    let χ := extChartAt I b
    let c := extChartAt S a
    let f := χ ∘ φ ∘ c.symm
    let O := c.target ∩ c.symm ⁻¹' (φ ⁻¹' χ.source)
    IsOpen O ∧ ContDiffOn ℝ ∞ f O ∧ (∀ z ∈ c.source, φ z ∈ χ.source → c z ∈ O) ∧
      ∀ z ∈ c.source, φ z ∈ χ.source → f (c z) = χ (φ z) ∧ ∀ v : TangentSpace S z,
        fderiv ℝ f (c z) (chartD S a z v) = chartD I b (φ z) (mfderiv S I φ z v) := by
  intro χ c f O
  have hO : IsOpen O := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) ((isOpen_extChartAt_source b).preimage hφ.continuous)
  have hm (z) (hz : z ∈ c.source) (hφz : φ z ∈ χ.source) : c z ∈ O :=
    ⟨c.map_source hz,by rw [mem_preimage,c.left_inv hz]; exact hφz⟩
  have hf : ContDiffOn ℝ ∞ f O := by
    have h₁ : ContMDiffOn I 𝓘(ℝ,E) ∞ χ χ.source := by
      have := contMDiffOn_extChartAt (I := I) (x := b) (n := ∞)
      rwa [← extChartAt_source I] at this
    have h₂ : ContMDiffOn 𝓘(ℝ,F) S ∞ c.symm c.target := contMDiffOn_extChartAt_symm a
    exact (h₁.comp ((hφ.contMDiffOn (s := univ)).comp (h₂.mono inter_subset_left)
      fun _ _ => mem_univ _) fun y hy => hy.2).contDiffOn
  refine ⟨hO,hf,hm,fun z hz hφz => ⟨?_,fun v => ?_⟩⟩
  · exact congrArg (fun x => χ (φ x)) (c.left_inv hz)
  · have hd := (hf.contDiffAt (hO.mem_nhds (hm z hz hφz))).differentiableAt (by simp)
    have hc : MDifferentiableAt S 𝓘(ℝ,F) c z :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hz)
    have hχ : MDifferentiableAt I 𝓘(ℝ,E) χ (φ z) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hφz)
    have he : f ∘ c =ᶠ[𝓝 z] χ ∘ φ := by
      filter_upwards [extChartAt_source_mem_nhds' hz] with x hx
      exact congrArg (fun x => χ (φ x)) (c.left_inv hx)
    have h₁ := he.mfderiv_eq (I := S) (I' := 𝓘(ℝ,E))
    rw [mfderiv_comp z hd.mdifferentiableAt hc,
      mfderiv_comp z hχ (hφ.mdifferentiable (by simp) z),mfderiv_eq_fderiv] at h₁
    exact DFunLike.congr_fun h₁ v

variable (hg : SmoothMetric I g) (hN : SmoothMetric 𝓘(ℝ,F) (inducedField 𝓘(ℝ,F) I φ g))
    {Y : ∀ p : M, TangentSpace I p}

/-- The restriction of a field to an immersed manifold, by orthogonal projection. -/
def restriction (φ : N → M) (g : BilinearField I M) (Y : ∀ p : M, TangentSpace I p) (q : N) :
    TangentSpace S q :=
  (inducedField S I φ g q).inverse ((g (φ q) (Y (φ q))).comp (mfderiv S I φ q))

include hN in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem restriction_pair (q : N) (w : TangentSpace S q) :
    inducedField S I φ g q (restriction φ g Y q) w = g (φ q) (Y (φ q)) (mfderiv S I φ q w) := by
  haveI : IsManifold S 1 N := .of_le (n := ∞) (by simp)
  have hi : (inducedField S I φ g q).IsInvertible := hN.invertible q
  exact DFunLike.congr_fun (hi.self_apply_inverse _) w

include hN in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem push_restriction {q : N}
    (hY : Y (φ q) ∈ LinearMap.range (mfderiv S I φ q).toLinearMap) :
    mfderiv S I φ q (restriction φ g Y q) = Y (φ q) := by
  obtain ⟨v,hv⟩ := hY
  have hv' : mfderiv S I φ q v = Y (φ q) := hv
  have he : restriction φ g Y q = v := by
    apply hN.nondegenerate q
    ext w
    rw [restriction_pair hN,← hv']
    rfl
  rw [he,hv']

include hg hN in
/-- The restriction of a C¹ field is C¹. -/
theorem restriction_regular (hφ : ContMDiff S I ∞ φ) (hY : IsC1Field I Y) :
    IsC1Field S (restriction φ g Y) := by
  haveI : IsManifold S 1 N := .of_le (n := ∞) (by simp)
  intro q a hq
  · let χ := extChartAt I (φ q)
    let c := extChartAt S a
    let f := χ ∘ φ ∘ c.symm
    obtain ⟨hO,hf,hm,hd⟩ := immersion_chart (I := I) hφ a (φ q)
    have hp := mem_extChartAt_source (I := I) (φ q)
    obtain ⟨U,A⟩ := hg.representative_spec (φ q)
    obtain ⟨K,D,B⟩ := hN.local_extension q a hq
    obtain ⟨Yχ,W,C⟩ := hY (φ q) (φ q) hp
    let O := c.target ∩ c.symm ⁻¹' (φ ⁻¹' χ.source)
    let R := O ∩ f ⁻¹' (U ∩ W) ∩ D
    have hfq : f (c q) = χ (φ q) := (hd q hq hp).1
    have hR : IsOpen R := (hf.continuousOn.isOpen_inter_preimage hO
      (A.metric.isOpen.inter C.isOpen)).inter B.metric.isOpen
    have hR₁ : R ⊆ O := fun _ h => h.1.1
    have hf₁ : ContDiffOn ℝ 1 f R := (hf.mono hR₁).of_le (by simp)
    have hf₂ : ContDiffOn ℝ 1 (fderiv ℝ f) R :=
      (((hf.fderiv_of_isOpen hO (m := ∞) (by simp)).of_le (by simp))).mono hR₁
    let Z : F → F := fun x => (K x).inverse
      ((hg.representative (φ q) (f x) (Yχ (f x))).comp (fderiv ℝ f x))
    have hK : ContDiffOn ℝ 1 (fun x => (K x).inverse) R := by
      intro x hx
      exact (B.metric.invertible x hx.2).contDiffAt_map_inverse.comp_contDiffWithinAt x
        ((B.metric.smooth.contDiffAt (B.metric.isOpen.mem_nhds hx.2)).of_le
          (by simp)).contDiffWithinAt
    have hZ : ContDiffOn ℝ 1 Z R := hK.clm_apply
      ((((A.metric.smooth.of_le (by simp)).comp hf₁ fun x hx => hx.1.2.1).clm_apply
        (C.regular.comp hf₁ fun x hx => hx.1.2.2)).clm_comp hf₂)
    refine ⟨Z,R,hR,⟨⟨hm q hq hp,?_⟩,B.mem⟩,hZ,?_⟩
    · rw [mem_preimage,hfq]
      exact ⟨A.mem,C.mem⟩
    · rintro x ⟨hx,hxR⟩
      obtain ⟨z,hz,rfl⟩ := c.surjOn hx
      have hz₁ : φ z ∈ χ.source := by
        have := (hR₁ hxR).2
        rwa [mem_preimage,mem_preimage,c.left_inv hz] at this
      have hfz : f (c z) = χ (φ z) := (hd z hz hz₁).1
      have hu : χ (φ z) ∈ U ∩ W := hfz ▸ hxR.1.2
      rw [vectorEntry_apply hz]
      have hi := B.metric.invertible (c z) hxR.2
      apply hi.injective
      ext v
      obtain ⟨v,rfl⟩ := (chartD_invertible S hz).surjective v
      have e₁ : K (c z) (Z (c z)) (chartD S a z v) = g (φ z) (Y (φ z)) (mfderiv S I φ z v) := by
        change K (c z) ((K (c z)).inverse _) _ = _
        rw [hi.self_apply_inverse]
        change hg.representative (φ q) (f (c z)) (Yχ (f (c z))) (fderiv ℝ f (c z) _) = _
        rw [(hd z hz hz₁).2,hfz,C.eval hz₁ hu.2]
        exact A.eval hz₁ hu.1 _ _
      have e₂ : K (c z) (chartD S a z (restriction φ g Y z)) (chartD S a z v) =
          inducedField S I φ g z (restriction φ g Y z) v := B.eval hz hxR.2 _ _
      exact e₁.trans ((restriction_pair hN z v).symm.trans e₂.symm)
/-- `g(D_{dφ u} Y, dφ w) = φ^*g(∇_u Z, w)`. -/
theorem tangent_connection (hφ : ContMDiff S I ∞ φ) (hY : IsC1Field I Y)
    {Z : ∀ q : N, TangentSpace S q} (hZ : IsC1Field S Z)
    (hr : ∀ q, mfderiv S I φ q (Z q) = Y (φ q)) (q : N) (u w : TangentSpace S q) :
    g (φ q) (hg.vectorDerivative Y (φ q) (mfderiv S I φ q u)) (mfderiv S I φ q w) =
      inducedField S I φ g q (hN.vectorDerivative Z q u) w := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  haveI : IsManifold S 1 N := .of_le (n := ∞) (by simp)
  let χ := extChartAt I (φ q)
  let c := extChartAt S q
  let f := χ ∘ φ ∘ c.symm
  obtain ⟨hO,hf,hm,hd⟩ := immersion_chart (I := I) hφ q (φ q)
  have hq := mem_extChartAt_source (I := S) q
  have hp := mem_extChartAt_source (I := I) (φ q)
  have hyO := hm q hq hp
  obtain ⟨U,A⟩ := hg.representative_spec (φ q)
  obtain ⟨D,B⟩ := hN.representative_spec q
  obtain ⟨Yχ,W,C⟩ := hY (φ q) (φ q) hp
  obtain ⟨Zc,W',C'⟩ := hZ q q hq
  have hfq : f (c q) = χ (φ q) := (hd q hq hp).1
  have hcs : ContinuousAt c.symm (c q) := continuousAt_extChartAt_symm q
  have hnear : ∀ᶠ x in 𝓝 (c q), ∃ z ∈ c.source, c z = x ∧ φ z ∈ χ.source ∧ χ (φ z) ∈ U ∧
      χ (φ z) ∈ W ∧ x ∈ D ∧ x ∈ W' := by
    have h₁ : ∀ᶠ x in 𝓝 (c q), f x ∈ U ∩ W := by
      refine (hf.continuousOn.continuousAt (hO.mem_nhds hyO)).preimage_mem_nhds ?_
      rw [show (extChartAt I (φ q) ∘ φ ∘ (extChartAt S q).symm) (extChartAt S q q) =
        χ (φ q) from hfq]
      exact (A.metric.isOpen.inter C.isOpen).mem_nhds ⟨A.mem,C.mem⟩
    filter_upwards [hO.mem_nhds hyO,h₁,B.metric.isOpen.mem_nhds B.mem,C'.isOpen.mem_nhds C'.mem]
      with x hx hx₁ hx₂ hx₃
    exact ⟨c.symm x,c.map_target hx.1,c.right_inv hx.1,hx.2,hx₁.1,hx₁.2,hx₂,hx₃⟩
  have hi : ∀ᶠ x in 𝓝 (c q), ∀ v w, hN.representative q x v w =
      hg.representative (φ q) (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
    filter_upwards [hnear] with x ⟨z,hz,hx,hz₁,hz₂,_,hxD,_⟩ v w
    subst hx
    obtain ⟨v,rfl⟩ := (chartD_invertible S hz).surjective v
    obtain ⟨w,rfl⟩ := (chartD_invertible S hz).surjective w
    rw [(hd z hz hz₁).2,(hd z hz hz₁).2,show f (c z) = χ (φ z) from (hd z hz hz₁).1]
    exact (B.eval hz hxD v w).trans (A.eval hz₁ hz₂ _ _).symm
  have hrel : ∀ᶠ x in 𝓝 (c q), fderiv ℝ f x (Zc x) = Yχ (f x) := by
    filter_upwards [hnear] with x ⟨z,hz,hx,hz₁,_,hz₃,_,hxW⟩
    subst hx
    rw [C'.eval hz hxW,(hd z hz hz₁).2,hr,show f (c z) = χ (φ z) from (hd z hz hz₁).1,
      C.eval hz₁ hz₃]
  have hfU : f (c q) ∈ U := hfq ▸ A.mem
  have hYd : DifferentiableAt ℝ Yχ (f (c q)) := by
    rw [hfq]
    exact (C.regular.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt one_ne_zero
  have hZd : DifferentiableAt ℝ Zc (c q) :=
    (C'.regular.contDiffAt (C'.isOpen.mem_nhds C'.mem)).differentiableAt one_ne_zero
  have key := immersion_connection A.metric B.metric B.mem
    (hf.contDiffAt (hO.mem_nhds hyO)) hfU hi hYd hZd hrel (chartD S q q u) (chartD S q q w)
  have e₁ : chartD I (φ q) (φ q) (hg.vectorDerivative Y (φ q) (mfderiv S I φ q u)) =
      fderiv ℝ Yχ (f (c q)) (fderiv ℝ f (c q) (chartD S q q u)) +
        christoffel (hg.representative (φ q)) (f (c q)) (fderiv ℝ f (c q) (chartD S q q u))
          (Yχ (f (c q))) := by
    rw [(hd q hq hp).2,hfq]
    exact C.connection A _
  have e₂ : chartD S q q (hN.vectorDerivative Z q u) = _ := C'.connection B u
  refine ((A.eval hp A.mem _ _).symm.trans ?_).trans (B.eval hq B.mem _ _)
  rw [e₁,e₂,← (hd q hq hp).2 w,← hfq]
  exact key

end Manifold

end Curvature.Coarea
