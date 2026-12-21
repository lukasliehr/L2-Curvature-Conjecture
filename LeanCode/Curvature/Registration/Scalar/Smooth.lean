import Curvature.Registration.Scalar.Frame
import Curvature.Registration.Physical.Basic

/-!
# Smooth transport fields in the physical charts

Smooth label components give actual smooth germs in every extended
ambient chart. The inverse of the forward chart differential changes
the transported linear map from the product frame to the coordinate
frame. The forward differential also computes the full derivative of
the position in product coordinates, including at the two faces.

See `sc:registration:scalar-existence`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Target)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} {χ : OpenPartialHomeomorph N X} {s : ℝ} {x : N}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

def components (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (F : ℝ × N → M) (χ : OpenPartialHomeomorph N X)
    (Y : M → Target) (L : ∀ p : M, TangentSpace I p →L[ℝ] Target) (z : Domain) : State :=
  let x := χ.symm z.2
  (Y (F (z.1,x)), (L (F (z.1,x))).comp (frame I g t F χ z.1 x))

theorem components_apply (hx : x ∈ χ.source) :
    components I g t F χ Y L (s,χ x) =
    (Y (F (s,x)), (L (F (s,x))).comp (frame I g t F χ s x)) := by
  exact congrArg (fun y => (Y (F (s,y)), (L (F (s,y))).comp (frame I g t F χ s y))) (χ.left_inv hx)

def SmoothLinear (I : ModelWithCorners ℝ E H)
    (L : ∀ p : M, TangentSpace I p →L[ℝ] Target) : Prop :=
  ∀ p a, p ∈ (extChartAt I a).source →
    ∃ (R : E → E →L[ℝ] Target) (U : Set E),
      IsOpen U ∧ extChartAt I a p ∈ U ∧ ContDiffOn ℝ ∞ R U ∧
        ∀ q ∈ (extChartAt I a).source, extChartAt I a q ∈ U →
          R (extChartAt I a q) = (L q).comp (chartD I a q).inverse

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    (P : NormalLapse.Product (V := X) I g J t F)

include P in
theorem components_inverse (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) {a : M} (R : NormalLapse.Rep I J F χ a) (hr : (s,χ x) ∈ R.D) :
    (components I g t F χ Y L (s,χ x)).2.comp (fderiv ℝ R.f (s,χ x)).inverse =
    (L (F (s,x))).comp (chartD I a (F (s,x))).inverse := by
  rw [components_apply hx]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply]
  apply congrArg (L (F (s,x)))
  have hi := chartD_invertible I (R.maps s hs x hx hr)
  apply hi.injective
  rw [hi.self_apply_inverse,← ContinuousLinearMap.comp_apply,frame_chart P hχ hs hx R hr,
    (R.invertible _ ⟨⟨hs,χ.map_source hx⟩,hr⟩).self_apply_inverse]

section Physical

variable [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F 0 T γ) (hs : h.Smooth)
    (hg : ∀ χ ∈ maximalAtlas S ∞ N, ∀ z ∈ J.carrier ×ˢ χ.target,
      Coarea.ExtendsAt ∞ (J.carrier ×ˢ χ.target) z (components I g t F χ Y L))

include h in
private theorem physical_label (p : M) : F (t p,h.param.label p) = p := by
  rw [← h.param.fst_inverse]
  exact h.param.homeo.apply_symm_apply p

include hs hg in
theorem components_chart {p a : M} (ha : p ∈ (extChartAt I a).source) :
    ∃ (Y' : E → Target) (L' : E → E →L[ℝ] Target) (U : Set E),
      IsOpen U ∧ extChartAt I a p ∈ U ∧ ContDiffOn ℝ ∞ Y' U ∧ ContDiffOn ℝ ∞ L' U ∧
        ∀ q ∈ (extChartAt I a).source, extChartAt I a q ∈ U →
          Y' (extChartAt I a q) = Y q ∧
          L' (extChartAt I a q) = (L q).comp (chartD I a q).inverse := by
  let χ := chartAt X (h.param.label p)
  have hc : χ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas (h.param.label p)
  have hx : h.param.label p ∈ χ.source := mem_chart_source _ _
  have ht := hs.1.values p
  let z := (t p,χ (h.param.label p))
  have hz : z ∈ J.carrier ×ˢ χ.target := ⟨ht,χ.map_source hx⟩
  obtain ⟨R,hr⟩ := hs.1.chart χ hc _ ht _ hx a (by rwa [physical_label h])
  obtain ⟨G,U,hu,hp,hG,he⟩ := hs.2 χ hc p hx a ha
  obtain ⟨Z,V,hv,hm,hZ,hz'⟩ := hg χ hc z hz
  let B := {f : Domain →L[ℝ] E | f.IsInvertible}
  have hb : IsOpen B := ContinuousLinearEquiv.isOpen
  have hb' : ContDiffOn ℝ ∞ ContinuousLinearMap.inverse B :=
    hb.contDiffOn_iff.mpr fun _ hA => ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hA
  have hd := R.smooth.fderiv_of_isOpen R.isOpen (m := ∞) (by simp)
  let W := V ∩ (R.D ∩ (fderiv ℝ R.f) ⁻¹' B)
  have hw : IsOpen W := hv.inter (hd.continuousOn.isOpen_inter_preimage R.isOpen hb)
  have hw' : G (extChartAt I a p) ∈ W := by
    rw [(he p ha hp).2]
    exact ⟨hm,hr,R.invertible z ⟨hz,hr⟩⟩
  let H := fun u => (Z u).2.comp (fderiv ℝ R.f u).inverse
  have hH : ContDiffOn ℝ ∞ H W := (hZ.snd.mono inter_subset_left).clm_comp
    (hb'.comp (hd.mono (fun _ hw => hw.2.1)) (fun _ hw => hw.2.2))
  refine ⟨(fun u => (Z (G u)).1),H ∘ G,U ∩ G ⁻¹' W,
    hG.continuousOn.isOpen_inter_preimage hu hw,⟨hp,hw'⟩,
    ((hZ.fst.mono (show W ⊆ V from inter_subset_left)).comp
      (hG.mono inter_subset_left) inter_subset_right),
    hH.comp (hG.mono inter_subset_left) inter_subset_right,?_⟩
  intro q hq hq'
  obtain ⟨hy,heq⟩ := he q hq hq'.1
  have hqW : (t q,χ (h.param.label q)) ∈ W := by rw [← heq]; exact hq'.2
  have heZ : Z (t q,χ (h.param.label q)) =
      components I g t F χ Y L (t q,χ (h.param.label q)) :=
    hz' ⟨⟨hs.1.values q,χ.map_source hy⟩,hqW.1⟩
  simp only [Function.comp_apply,heq]
  unfold H
  rw [heZ,components_inverse hs.1 hc (hs.1.values q) hy R hqW.2.1,components_apply hy,
    physical_label h]
  exact ⟨rfl,rfl⟩

include hs hg in
theorem smooth_of_components :
    ContMDiff I A ∞ Y ∧ HasChartExtensions I A Y ∧ SmoothLinear I L := by
  refine ⟨?_,?_,?_⟩
  · intro p
    have hp := mem_extChartAt_source (I := I) p
    obtain ⟨f,_,_,ho,hm,hf,_,he⟩ := components_chart h hs hg hp
    apply (((hf.contDiffAt (ho.mem_nhds hm)).contMDiffAt).comp p
      contMDiffAt_extChartAt).congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds' hp,
      (continuousAt_extChartAt' hp).preimage_mem_nhds (ho.mem_nhds hm)] with q hq hu
    exact (he q hq hu).1.symm
  · intro p a b ha _
    obtain ⟨f,_,U,ho,hm,hf,_,he⟩ := components_chart h hs hg ha
    refine ⟨f,U,ho,hm,hf,?_,?_⟩
    · rw [extChartAt_model_space_eq_id]
      exact fun _ _ _ => mem_univ _
    · rw [extChartAt_model_space_eq_id]
      exact fun q hq hu => (he q hq hu).1
  · intro p a ha
    obtain ⟨_,f,U,ho,hm,_,hf,he⟩ := components_chart h hs hg ha
    exact ⟨f,U,ho,hm,hf,fun q hq hu => (he q hq hu).2⟩

end Physical

include P in
theorem components_deriv (he : HasChartExtensions I A Y) (hχ : χ ∈ maximalAtlas S ∞ N)
    (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (v : Domain) :
    fderivWithin ℝ (fun z => (components I g t F χ Y L z).1) (J.carrier ×ˢ χ.target)
      (s,χ x) v = mvfderiv I Y (F (s,x)) (frame I g t F χ s x v) := by
  let p := F (s,x)
  let z := (s,χ x)
  let U := J.carrier ×ˢ χ.target
  have hz : z ∈ U := ⟨hs,χ.map_source hx⟩
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨R,hr⟩ := P.chart χ hχ s hs x hx p hp
  obtain ⟨f,V,hf⟩ := he p p (Y p) hp (mem_extChartAt_source _)
  have heq : Y =ᶠ[𝓝 p] f ∘ extChartAt I p := by
    filter_upwards [extChartAt_source_mem_nhds' hp,
      (continuousAt_extChartAt' hp).preimage_mem_nhds (hf.isOpen.mem_nhds hf.mem)] with q hq hu
    rw [Function.comp_apply,hf.agrees q hq hu,extChartAt_model_space_eq_id]
    rfl
  have hd := (hf.smooth.contDiffAt (hf.isOpen.mem_nhds hf.mem)).differentiableAt (by simp)
  have hd' := (R.smooth.contDiffAt (R.isOpen.mem_nhds hr)).differentiableAt (by simp)
  have hRe : R.f z = extChartAt I p p := R.agrees s hs x hx hr
  have hv : R.f z ∈ V := hRe.symm ▸ hf.mem
  have heq' : (fun r => (components I g t F χ Y L r).1) =ᶠ[𝓝[U] z] f ∘ R.f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (R.isOpen.mem_nhds hr),
      mem_nhdsWithin_of_mem_nhds (hd'.continuousAt.preimage_mem_nhds
        (hf.isOpen.mem_nhds hv))] with r hu hw hv'
    obtain ⟨y,hy,hy'⟩ := χ.surjOn hu.2
    have hw' : (r.1,χ y) ∈ R.D := by rwa [hy']
    have hv'' : extChartAt I p (F (r.1,y)) ∈ V := by
      rw [← R.agrees _ hu.1 _ hy hw',hy']
      exact hv'
    change Y (F (r.1,χ.symm r.2)) = f (R.f (r.1,r.2))
    rw [← hy',R.agrees _ hu.1 _ hy hw',hf.agrees _ (R.maps _ hu.1 _ hy hw') hv'',
      extChartAt_model_space_eq_id]
    change Y (F (r.1,χ.symm (χ y))) = Y (F (r.1,y))
    rw [χ.left_inv hy]
  have hM : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hD : mvfderiv I Y p = (fderiv ℝ f (extChartAt I p p)).comp (chartD I p p) := by
    unfold mvfderiv
    rw [heq.mfderiv_eq,mfderiv_comp _ hd.mdifferentiableAt hM,mfderiv_eq_fderiv]
    rfl
  have hd'' : DifferentiableAt ℝ f (R.f z) := hRe.symm ▸ hd
  have hw := (hd''.hasFDerivAt.comp z hd'.hasFDerivAt).hasFDerivWithinAt
    (s := U)
  have hw' := hw.fderivWithin ((J.uniqueDiff.prod χ.open_target.uniqueDiffOn) _ hz)
  rw [hRe] at hw'
  rw [heq'.fderivWithin_eq_of_mem hz,hw',hD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (chartD I p p),frame_chart P hχ hs hx R hr]

include P in
theorem linear_eq_deriv (he : HasChartExtensions I A Y) (hχ : χ ∈ maximalAtlas S ∞ N)
    (hs : s ∈ J.carrier) (hx : x ∈ χ.source)
    (hd : fderivWithin ℝ (fun z => (components I g t F χ Y L z).1) (J.carrier ×ˢ χ.target)
      (s,χ x) = (components I g t F χ Y L (s,χ x)).2) :
    L (F (s,x)) = mvfderiv I Y (F (s,x)) := by
  ext1 u
  obtain ⟨v,rfl⟩ := (frame_invertible P hχ hs hx).surjective u
  have H := components_deriv (L := L) P he hχ hs hx v
  rw [hd,components_apply hx] at H
  exact H

include P in
theorem components_germ (he : HasChartExtensions I A Y) (hL : SmoothLinear I L)
    (hχ : χ ∈ maximalAtlas S ∞ N) :
    ∀ z ∈ J.carrier ×ˢ χ.target,
      Coarea.ExtendsAt ∞ (J.carrier ×ˢ χ.target) z (components I g t F χ Y L) := by
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  let p := F (s,x)
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨R,hr⟩ := P.chart χ hχ s hs x hx p hp
  obtain ⟨f,U,hf⟩ := he p p (Y p) hp (mem_extChartAt_source _)
  obtain ⟨G,V,hv,hm,hG,heG⟩ := hL p p hp
  let W := R.D ∩ R.f ⁻¹' (U ∩ V)
  have hw : IsOpen W := R.smooth.continuousOn.isOpen_inter_preimage R.isOpen (hf.isOpen.inter hv)
  have hm' : (s,χ x) ∈ W := by
    refine ⟨hr,?_⟩
    rw [Set.mem_preimage,R.agrees _ hs _ hx hr]
    exact ⟨hf.mem,hm⟩
  let Z := fun r => (f (R.f r),(G (R.f r)).comp (fderiv ℝ R.f r))
  have hd := R.smooth.fderiv_of_isOpen R.isOpen (m := ∞) (by simp)
  have hZ : ContDiffOn ℝ ∞ Z W :=
    (hf.smooth.comp (R.smooth.mono inter_subset_left) (fun _ hw => hw.2.1)).prodMk
      ((hG.comp (R.smooth.mono inter_subset_left) (fun _ hw => hw.2.2)).clm_comp
        (hd.mono inter_subset_left))
  refine ⟨Z,W,hw,hm',hZ,?_⟩
  rintro ⟨r,z⟩ ⟨⟨ht,hz⟩,hw⟩
  obtain ⟨b,hb,rfl⟩ := χ.surjOn hz
  have hq := R.maps r ht b hb hw.1
  have hu : extChartAt I p (F (r,b)) ∈ U ∩ V := by
    rw [← R.agrees r ht b hb hw.1]
    exact hw.2
  unfold Z
  rw [R.agrees _ ht _ hb hw.1,hf.agrees _ hq hu.1,heG _ hq hu.2,
    ← frame_chart P hχ ht hb R hw.1,components_apply hb,extChartAt_model_space_eq_id]
  refine Prod.ext rfl ?_
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply,(chartD_invertible I hq).inverse_apply_self]

end Curvature.Registration.Scalar
