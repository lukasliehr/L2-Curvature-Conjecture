import Curvature.Geometry.Temporal.Regularity.Frame
import Curvature.Registration.ProductIsometry.Metric

/-!
# Joint regularity of a normal parametrization at interior times

For the comparison of the Cauchy property with limits of curves in the labels. The clock is only
assumed to be `C¹`. At interior times the parametrization `F(s,x)` is jointly `C¹` with the
derivative `(a,v) ↦ a n T + dF_s(v)`, which is an isomorphism. By the inverse function theorem the
label map is `C¹` at these times too.
-/

open Filter Set IsManifold Manifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Showcase.Global

open Harmonic (X)
open Temporal (Leaf Model Parametrization Space ambient inLabels region)

local notation "S₃" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "C₄" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold S₃ ∞ N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} (P : Parametrization I g J t F)

include P

omit [IsManifold S₃ ∞ N] in
/-- In charts the parametrization is `C¹` at interior times. -/
theorem chart_contDiffAt {χ : OpenPartialHomeomorph N X} (hχ : χ ∈ maximalAtlas S₃ ∞ N) {a : M}
    {z : Model} (hz : z ∈ region I J F χ a) (hs : z.1 ∈ interior J.carrier) :
    ContDiffAt ℝ 1 (extChartAt I a ∘ inLabels F χ) z := by
  obtain ⟨K,U,hzK,hK,hne,hU,hsub,hn⟩ := P.region_box hz
  have hi : z.1 ∈ interior K := by
    rw [mem_interior_iff_mem_nhds] at hs ⊢
    have h := hn z.1 hzK.1
    rwa [nhdsWithin_eq_nhds.mpr hs] at h
  exact (P.regular χ hχ a K U hK hne hU hsub).joint.contDiffAt
    ((isOpen_interior.prod hU).mem_nhds ⟨hi,hzK.2⟩)

omit [ChartedSpace X N] [IsManifold S₃ ∞ N] P in
theorem mem_region {s : ℝ} (hs : s ∈ J.carrier) {χ : OpenPartialHomeomorph N X} {x : N}
    (hx : x ∈ χ.source) {a : M} (ha : F (s,x) ∈ (extChartAt I a).source) :
    (s,χ x) ∈ region I J F χ a := by
  refine ⟨⟨hs,χ.map_source hx⟩,?_⟩
  change F (s,χ.symm (χ x)) ∈ (extChartAt I a).source
  rwa [χ.left_inv hx]

/-- The parametrization is `C¹` at interior times. -/
theorem param_contMDiffAt {s : ℝ} (hs : s ∈ interior J.carrier) (x : N) :
    ContMDiffAt C₄ I 1 F (s,x) := by
  rw [contMDiffAt_iff_target]
  refine ⟨P.continuousOn.continuousAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hs) univ_mem),?_⟩
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas S₃ ∞ N := chart_mem_maximalAtlas x
  have hx : x ∈ χ.source := mem_chart_source X x
  have hz := mem_region (interior_subset hs) hx (mem_extChartAt_source (I := I) (F (s,x)))
  have hf := chart_contDiffAt P hχ hz hs
  have hc : ContMDiffAt C₄ 𝓘(ℝ,ℝ × X) 1 (fun q : ℝ × N => (q.1,χ q.2)) (s,x) := by
    have h₂ : ContMDiffAt S₃ S₃ 1 χ x :=
      (contMDiffAt_of_mem_maximalAtlas hχ hx).of_le (by simp)
    exact ContMDiffAt.prodMk_space contMDiffAt_fst (h₂.comp (s,x) contMDiffAt_snd)
  have hh := ContMDiffAt.comp (s,x) (I' := 𝓘(ℝ,ℝ × X))
    (g := extChartAt I (F (s,x)) ∘ inLabels F χ) hf.contMDiffAt hc
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [(χ.open_source.preimage continuous_snd).mem_nhds
    (show ((s,x) : ℝ × N).2 ∈ χ.source from hx)] with q hq
  have he : χ.symm (χ q.2) = q.2 := χ.left_inv hq
  change _ = extChartAt I (F (s,x)) (F (q.1,χ.symm (χ q.2)))
  rw [he]
  rfl

variable [IsManifold I ∞ M]

/-- The derivative of the parametrization at interior times. -/
theorem param_deriv {s : ℝ} (hs : s ∈ interior J.carrier) (x : N) (a : ℝ)
    (v : TangentSpace S₃ x) :
    mfderiv C₄ I F (s,x) (a,v) = P.column ⟨s,interior_subset hs⟩ x a v := by
  have hd := (param_contMDiffAt P hs x).mdifferentiableAt one_ne_zero
  refine (mfderiv_prod_eq_add_apply (v := ((a,v) : TangentSpace C₄ (s,x))) hd).trans ?_
  have h₁ : mfderiv R₁ I (fun r => F (r,x)) s (1:ℝ) = normalVelocity I g t (F (s,x)) := by
    rw [← P.path_velocity (interior_subset hs) x,
      mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)]
  have h₂ : mfderiv R₁ I (fun r => F (r,x)) s a = a • normalVelocity I g t (F (s,x)) := by
    let A : ℝ →L[ℝ] TangentSpace I (F (s,x)) := mfderiv R₁ I (fun r => F (r,x)) s
    change A a = _
    rw [← h₁]
    change A a = a • A 1
    rw [← map_smul,smul_eq_mul,mul_one]
  exact congrArg (· + (show TangentSpace I (F (s,x)) from mfderiv S₃ I (ambient F s) x v)) h₂

variable [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)]

omit [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)] [IsManifold I ∞ M] [IsManifold S₃ ∞ N]
    [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)] in
theorem param_label (p : M) : F (t p,P.label p) = p := by
  rw [← P.fst_inverse p]
  exact P.homeo.apply_symm_apply p

/-- In charts the derivative of the parametrization is surjective at interior times. -/
theorem chart_deriv_surjective (h : Space I g J t) {χ : OpenPartialHomeomorph N X}
    (hχ : χ ∈ maximalAtlas S₃ ∞ N) {s : ℝ} (hs : s ∈ interior J.carrier) {x : N}
    (hx : x ∈ χ.source) {a : M} (ha : F (s,x) ∈ (extChartAt I a).source) :
    Function.Surjective (fderiv ℝ (extChartAt I a ∘ inLabels F χ) (s,χ x)) := by
  have hz := mem_region (interior_subset hs) hx ha
  have hf := (chart_contDiffAt P hχ hz hs).differentiableAt one_ne_zero
  have hxs : (inLabels F χ (s,χ x)) = F (s,x) := congrArg (fun y => F (s,y)) (χ.left_inv hx)
  -- the composition with the chart is the chart of the parametrization
  have hc : HasMFDerivAt C₄ 𝓘(ℝ,ℝ × X) (fun q : ℝ × N => (q.1,χ q.2)) (s,x)
      ((ContinuousLinearMap.fst ℝ ℝ X).prod ((mfderiv S₃ S₃ χ x).comp
        (ContinuousLinearMap.snd ℝ ℝ X))) := by
    have h₂ : HasMFDerivAt S₃ S₃ χ x (mfderiv S₃ S₃ χ x) :=
      ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₁ := hasMFDerivAt_fst (I := R₁) (I' := S₃) ((s,x) : ℝ × N)
    have h₃ := h₂.comp ((s,x) : ℝ × N) (hasMFDerivAt_snd (I := R₁) (I' := S₃) ((s,x) : ℝ × N))
    exact ⟨h₁.1.prodMk h₃.1,h₁.2.prodMk h₃.2⟩
  have hl := HasMFDerivAt.comp (s,x) (I' := 𝓘(ℝ,ℝ × X)) hf.hasFDerivAt.hasMFDerivAt hc
  have hF := (param_contMDiffAt P hs x).mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) (F (s,x)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hr := he.hasMFDerivAt.comp (s,x) hF.hasMFDerivAt
  have heq : (extChartAt I a ∘ inLabels F χ) ∘ (fun q : ℝ × N => (q.1,χ q.2)) =ᶠ[𝓝 (s,x)]
      extChartAt I a ∘ F := by
    filter_upwards [(χ.open_source.preimage continuous_snd).mem_nhds
      (show ((s,x) : ℝ × N).2 ∈ χ.source from hx)] with q hq
    have hq' : χ.symm (χ q.2) = q.2 := χ.left_inv hq
    change extChartAt I a (F (q.1,χ.symm (χ q.2))) = extChartAt I a (F q)
    rw [hq']
  have hd := hasMFDerivAt_unique hl (hr.congr_of_eventuallyEq heq)
  intro e
  obtain ⟨V,hV⟩ : ∃ V, chartD I a (F (s,x)) V = e :=
    ⟨_,(chartD_invertible I ha).self_apply_inverse e⟩
  obtain ⟨r,w,hw⟩ := P.column_surjective h ⟨s,interior_subset hs⟩ x V
  refine ⟨(r,mfderiv S₃ S₃ χ x w),?_⟩
  have h₁ := DFunLike.congr_fun hd ((r,w) : ℝ × X)
  refine h₁.trans ?_
  change chartD I a (F (s,x)) (mfderiv C₄ I F (s,x) (r,w)) = e
  rw [param_deriv P hs x r w,hw,hV]

/-- The label map is `C¹` at interior times. -/
theorem label_contMDiffAt (h : Space I g J t) {p : M} (hp : t p ∈ interior J.carrier) :
    ContMDiffAt I S₃ 1 P.label p := by
  have hl : Continuous P.label := P.homeo.symm.continuous.snd
  let χ := chartAt X (P.label p)
  have hχ : χ ∈ maximalAtlas S₃ ∞ N := chart_mem_maximalAtlas _
  have hx : P.label p ∈ χ.source := mem_chart_source X _
  let φ := extChartAt I p
  let z₀ : Model := (t p,χ (P.label p))
  have ha : F (t p,P.label p) ∈ (extChartAt I p).source := by
    rw [param_label P]
    exact mem_extChartAt_source p
  have hz : z₀ ∈ region I J F χ p := mem_region (interior_subset hp) hx ha
  let f : Model → E := extChartAt I p ∘ inLabels F χ
  have hf : ContDiffAt ℝ 1 f z₀ := chart_contDiffAt P hχ hz hp
  have hf₀ : f z₀ = φ p := by
    change φ (F (t p,χ.symm (χ (P.label p)))) = φ p
    rw [χ.left_inv hx,param_label P]
  have hs : Function.Surjective (fderiv ℝ f z₀) := chart_deriv_surjective P h hχ hp hx ha
  have hdim : finrank ℝ Model = finrank ℝ E := by
    rw [finrank_prod,finrank_self,h.slab.spatial,h.slab.dimension]
  let L : Model ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ f z₀).toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs,hs⟩
    ).toContinuousLinearEquiv
  have hL : HasFDerivAt f (L : Model →L[ℝ] E) z₀ := by
    have he : (L : Model →L[ℝ] E) = fderiv ℝ f z₀ := by ext <;> rfl
    rw [he]
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  let G := hf.localInverse hL one_ne_zero
  have hG : ContDiffAt ℝ 1 G (φ p) := hf₀ ▸ hf.to_localInverse hL one_ne_zero
  -- the coordinates of the clock and of the label agree with the local inverse
  let k : E → Model := fun e => (t (φ.symm e),χ (P.label (φ.symm e)))
  have hφ : φ.symm (φ p) = p := extChartAt_to_inv p
  have hsymm : ContinuousAt φ.symm (φ p) := continuousAt_extChartAt_symm p
  have hk₀ : k (φ p) = z₀ := by
    change (t (φ.symm (φ p)),χ (P.label (φ.symm (φ p)))) = _
    rw [hφ]
  have hk : Tendsto k (𝓝 (φ p)) (𝓝 z₀) := by
    rw [← hk₀]
    have h₁ : ContinuousAt (fun e => P.label (φ.symm e)) (φ p) :=
      hl.continuousAt.comp hsymm
    have h₂ : ContinuousAt χ (P.label (φ.symm (φ p))) := by
      rw [hφ]
      exact χ.continuousAt hx
    exact (h.slab.clock.continuous.continuousAt.comp hsymm).prodMk
      (ContinuousAt.comp (f := fun e => P.label (φ.symm e)) h₂ h₁)
  have hint : range I ∈ 𝓝 (φ p) :=
    mem_interior_iff_mem_nhds.mp ((h.slab.interior p).mpr hp)
  have htarget : φ.target ∈ 𝓝 (φ p) := by
    have := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.mpr hint] at this
  have hsource : ∀ᶠ e in 𝓝 (φ p), P.label (φ.symm e) ∈ χ.source := by
    refine (hl.continuousAt.comp hsymm).eventually (χ.open_source.mem_nhds ?_)
    change P.label (φ.symm (φ p)) ∈ χ.source
    rwa [hφ]
  have hfk : ∀ᶠ e in 𝓝 (φ p), f (k e) = e := by
    filter_upwards [htarget,hsource] with e he hes
    change φ (F (t (φ.symm e),χ.symm (χ (P.label (φ.symm e))))) = e
    rw [χ.left_inv hes,param_label P]
    exact φ.right_inv he
  have hGk : k =ᶠ[𝓝 (φ p)] G := by
    have hleft := hk.eventually (hf.hasStrictFDerivAt' hL one_ne_zero).eventually_left_inverse
    filter_upwards [hleft,hfk] with e h₁ h₂
    rw [h₂] at h₁
    exact h₁.symm
  have hkC : ContDiffAt ℝ 1 k (φ p) := hG.congr_of_eventuallyEq hGk
  rw [contMDiffAt_iff]
  refine ⟨hl.continuousAt,?_⟩
  have hsnd : ContDiffAt ℝ 1 (fun e => (k e).2) (φ p) := contDiffAt_snd.comp (φ p) hkC
  exact hsnd.contDiffWithinAt.congr_of_eventuallyEq (.of_forall fun e => by simp [k,χ,φ])
    (by simp [k,χ,φ])

end Curvature.Showcase.Global
