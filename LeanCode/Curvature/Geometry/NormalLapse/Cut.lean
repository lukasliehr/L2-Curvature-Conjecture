import Curvature.Atoms.Sheet.Cut
import Curvature.Geometry.NormalLapse.Relabel
import Curvature.Geometry.TimeCut.Leaf.Atlas
import Curvature.Geometry.TimeCut.Parametrization.Restriction
import Curvature.Strategy.SignedFamily.Fixed

/-!
# The restriction of a normal product to a time interval

The part of a normal product over a closed interval is a normal product for the restricted clock.
Its chart representatives are those of the given product followed by the smooth local inverse of
the inclusion of the cut. This is the restriction used in `st:fm145-1:fixed-phase`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse.Product

open TimeCut (Cut Structure)

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J K : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    (P : Product (V := V) I g J t F) (hK : K.carrier ⊆ J.carrier)

local notation "R" => 𝓡∂ 4

/-- The product map with values in the time cut. -/
def cutMap (z : ℝ × N) : Cut t K := by
  classical
  let s : K := if hz : z.1 ∈ K.carrier then ⟨z.1,hz⟩ else Classical.arbitrary K
  exact ⟨F (s.val,z.2),by
    rw [mem_preimage,P.level s.val (hK s.property)]
    exact s.property⟩

theorem cutMap_val {s : ℝ} (hs : s ∈ K.carrier) (x : N) :
    (P.cutMap hK (s,x)).val = F (s,x) := by
  classical
  simp only [cutMap,dif_pos hs]

variable [IsManifold I ∞ M] (C : Structure I t K)

omit [FiniteDimensional ℝ E] in
/-- The local inverse of the inclusion has an invertible derivative. -/
theorem forward_derivative (p a : Cut t K) (b : M) {f : E → EuclideanSpace ℝ (Fin 4)} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hb : p.val ∈ (extChartAt I b).source)
    (hp : extChartAt I b p.val ∈ U) : letI := C.charts
    (∀ z : Cut t K, z.val ∈ (extChartAt I b).source → extChartAt I b z.val ∈ U →
      z ∈ (extChartAt R a).source ∧ f (extChartAt I b z.val) = extChartAt R a z) →
    chartD R a p = (fderiv ℝ f (extChartAt I b p.val)).comp
      ((chartD I b p.val).comp (mfderiv R I Subtype.val p)) ∧
      (fderiv ℝ f (extChartAt I b p.val)).IsInvertible := by
  letI := C.charts
  letI := C.manifold
  intro hz
  have ha : p ∈ (extChartAt R a).source := (hz p hb hp).1
  have h₁ : HasMFDerivAt I 𝓘(ℝ,E) (extChartAt I b) p.val (chartD I b p.val) :=
    (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).hasMFDerivAt
  have h₂ : HasMFDerivAt R I Subtype.val p (mfderiv R I Subtype.val p) :=
    (C.smooth.mdifferentiable (by simp) p).hasMFDerivAt
  have h₃ : HasFDerivAt f (fderiv ℝ f (extChartAt I b p.val)) (extChartAt I b p.val) :=
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hc := h₃.hasMFDerivAt.comp p (h₁.comp p h₂)
  have he : f ∘ extChartAt I b ∘ Subtype.val =ᶠ[𝓝 p] extChartAt R a := by
    have hv : ContinuousAt (Subtype.val : Cut t K → M) p := continuous_subtype_val.continuousAt
    filter_upwards [hv.preimage_mem_nhds (extChartAt_source_mem_nhds' hb),
      ((continuousAt_extChartAt' hb).comp hv).preimage_mem_nhds (hU.mem_nhds hp)] with z hz' hU'
    exact (hz z hz' hU').2
  have hd : chartD R a p = (fderiv ℝ f (extChartAt I b p.val)).comp
      ((chartD I b p.val).comp (mfderiv R I Subtype.val p)) :=
    (hc.congr_of_eventuallyEq he.symm).mfderiv
  refine ⟨hd,?_⟩
  obtain ⟨A,hA⟩ := chartD_invertible R ha
  obtain ⟨B,hB⟩ := (chartD_invertible I hb).comp (C.invertible p)
  refine ⟨B.symm.trans A,ContinuousLinearMap.ext fun w => ?_⟩
  have h₄ := DFunLike.congr_fun hd (B.symm w)
  rw [← hA] at h₄
  refine h₄.trans ?_
  change fderiv ℝ f (extChartAt I b p.val)
    (((chartD I b p.val).comp (mfderiv R I Subtype.val p)) (B.symm w)) = _
  rw [← hB]
  exact congrArg _ (B.apply_symm_apply w)

/-- The restriction of a normal product to a closed time interval is a normal product. -/
theorem cut : letI := C.charts
    Product (V := V) R (C.metric g) K (t ∘ Subtype.val) (P.cutMap hK) := by
  letI := C.charts
  letI := C.manifold
  have hct : ContMDiff I 𝓘(ℝ,ℝ) 1 t := (Coarea.scalar_contMDiff P.clock).of_le (by simp)
  refine ⟨by simp,P.spatial,C.lorentzian P.metric,C.atlas,P.clock.comp C.extensions,fun p => ?_,
    ?_,fun p => ?_,fun s hs x => ?_,fun χ hχ s hs x hx a ha => ?_,fun s hs x a ha => ?_⟩
  · rw [C.clockSquare P.metric hct]
    exact P.timelike _
  · have he : Subtype.val ∘ (fun q : K × N => P.cutMap hK (q.1.val,q.2)) =
        (fun q : J × N => F (q.1.val,q.2)) ∘ Prod.map (K.inclusion hK) id :=
      funext fun q => P.cutMap_val hK q.1.property q.2
    have hi : Topology.IsEmbedding (Subtype.val ∘ fun q : K × N => P.cutMap hK (q.1.val,q.2)) := by
      rw [he]
      exact P.embedding.comp ((Topology.IsEmbedding.inclusion hK).prodMap Topology.IsEmbedding.id)
    exact Topology.IsEmbedding.of_comp
      (Topology.IsInducing.subtypeVal.continuous_iff.mpr hi.continuous) continuous_subtype_val hi
  · obtain ⟨⟨s,x⟩,hx⟩ := P.onto p.val
    have hs : s.val ∈ K.carrier := by
      have h₀ : F (s.val,x) = p.val := hx
      rw [← P.level s.val s.property x,h₀]
      exact p.property
    exact ⟨(⟨s.val,hs⟩,x),Subtype.ext ((P.cutMap_val hK hs x).trans hx)⟩
  · change t (P.cutMap hK (s,x)).val = s
    rw [P.cutMap_val hK hs,P.level s (hK hs)]
  · let p := P.cutMap hK (s,x)
    let b := p.val
    have hb : b ∈ (extChartAt I b).source := mem_extChartAt_source _
    have hpF : p.val = F (s,x) := P.cutMap_val hK hs x
    obtain ⟨Q,hQ⟩ := P.chart χ hχ s (hK hs) x hx b (by rw [← hpF]; exact hb)
    obtain ⟨f,U,hU,hpU,hf,hz⟩ := C.forward p a b ha hb
    have hQx : Q.f (s,χ x) = extChartAt I b p.val := by
      rw [Q.agrees s (hK hs) x hx hQ,hpF]
    have hmaps : ∀ s' ∈ K.carrier, ∀ x' ∈ χ.source, (s',χ x') ∈ Q.D ∩ Q.f ⁻¹' U →
        (P.cutMap hK (s',x')).val ∈ (extChartAt I b).source ∧
          Q.f (s',χ x') = extChartAt I b (P.cutMap hK (s',x')).val ∧
          extChartAt I b (P.cutMap hK (s',x')).val ∈ U := by
      intro s' hs' x' hx' hD
      have h₁ := Q.maps s' (hK hs') x' hx' hD.1
      have h₂ := Q.agrees s' (hK hs') x' hx' hD.1
      rw [← P.cutMap_val hK hs' x'] at h₁ h₂
      have h₃ : Q.f (s',χ x') ∈ U := hD.2
      exact ⟨h₁,h₂,h₂ ▸ h₃⟩
    refine ⟨⟨Q.D ∩ Q.f ⁻¹' U,f ∘ Q.f,Q.smooth.continuousOn.isOpen_inter_preimage Q.isOpen hU,
      hf.comp (Q.smooth.mono inter_subset_left) fun _ h => h.2,fun s' hs' x' hx' hD => ?_,
      fun s' hs' x' hx' hD => ?_,fun z hz' => ?_⟩,hQ,by
        change Q.f (s,χ x) ∈ U
        rw [hQx]
        exact hpU⟩
    · obtain ⟨h₁,h₂,h₃⟩ := hmaps s' hs' x' hx' hD
      exact (hz _ h₁ h₃).1
    · obtain ⟨h₁,h₂,h₃⟩ := hmaps s' hs' x' hx' hD
      rw [Function.comp_apply,h₂]
      exact (hz _ h₁ h₃).2
    · obtain ⟨⟨hs',hy⟩,hD⟩ := hz'
      have hx' := χ.map_target hy
      have hzx : (z.1,χ (χ.symm z.2)) = z := Prod.ext rfl (χ.right_inv hy)
      obtain ⟨h₁,h₂,h₃⟩ := hmaps z.1 hs' (χ.symm z.2) hx' (by rw [hzx]; exact hD)
      rw [hzx] at h₂
      have hi := (forward_derivative C _ a b hU hf h₁ h₃ hz).2
      rw [← h₂] at hi
      have h₄ : HasFDerivAt (f ∘ Q.f) ((fderiv ℝ f (Q.f z)).comp (fderiv ℝ Q.f z)) z := by
        refine HasFDerivAt.comp z ?_ ?_
        · exact ((hf.contDiffAt (hU.mem_nhds hD.2)).differentiableAt (by simp)).hasFDerivAt
        · exact ((Q.smooth.contDiffAt (Q.isOpen.mem_nhds hD.1)).differentiableAt
            (by simp)).hasFDerivAt
      rw [h₄.fderiv]
      exact hi.comp (Q.invertible z ⟨⟨hK hs',hy⟩,hD.1⟩)
  · let p := P.cutMap hK (s,x)
    let b := p.val
    have hb : b ∈ (extChartAt I b).source := mem_extChartAt_source _
    have hpF : p.val = F (s,x) := P.cutMap_val hK hs x
    obtain ⟨f,U,hU,hpU,hf,hz⟩ := C.forward p a b ha hb
    have hv := (P.velocity s (hK hs) x b (by rw [← hpF]; exact hb)).mono hK
    rw [← hpF] at hv
    have h₃ : HasFDerivAt f (fderiv ℝ f (extChartAt I b p.val)) (extChartAt I b (F (s,x))) := by
      rw [← hpF]
      exact ((hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    have hc := h₃.comp_hasDerivWithinAt s hv
    have hd := (forward_derivative C p a b hU hf hb hpU hz).1
    have he : chartD R a p (Curvature.normalVelocity R (C.metric g) (t ∘ Subtype.val) p) =
        fderiv ℝ f (extChartAt I b p.val)
          (chartD I b p.val (Curvature.normalVelocity I g t p.val)) := by
      rw [← C.normalVelocity P.metric hct p]
      exact DFunLike.congr_fun hd _
    rw [← he] at hc
    have hF : ContinuousWithinAt (fun r => F (r,x)) K.carrier s := by
      have h₅ : Continuous fun r : J => F (r.val,x) :=
        P.embedding.continuous.comp (continuous_id.prodMk continuous_const)
      exact (continuousOn_iff_continuous_restrict.mpr h₅ s (hK hs)).mono hK
    have hs₀ : F (s,x) ∈ (extChartAt I b).source := by rw [← hpF]; exact hb
    have hU₀ : extChartAt I b (F (s,x)) ∈ U := by rw [← hpF]; exact hpU
    have hFc : ContinuousWithinAt (fun r => extChartAt I b (F (r,x))) K.carrier s :=
      ContinuousAt.comp_continuousWithinAt (f := fun r => F (r,x)) (continuousAt_extChartAt' hs₀) hF
    refine hc.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,hF.eventually (extChartAt_source_mem_nhds' hs₀),
        hFc.eventually (hU.mem_nhds hU₀)] with r hr h₁ h₂
      have h₆ := P.cutMap_val hK hr x
      rw [← h₆] at h₁
      have h₂' : extChartAt I b (F (r,x)) ∈ U := h₂
      rw [← h₆] at h₂'
      change extChartAt R a (P.cutMap hK (r,x)) = f (extChartAt I b (F (r,x)))
      rw [← h₆]
      exact (hz _ h₁ h₂').2.symm
    · change extChartAt R a (P.cutMap hK (s,x)) = f (extChartAt I b (F (s,x)))
      rw [← hpF]
      exact (hz p hb hpU).2.symm

end Curvature.NormalLapse.Product
