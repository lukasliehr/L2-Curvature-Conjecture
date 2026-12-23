import Curvature.Geometry.LocalInverse
import Curvature.ProductSlab.PullbackMeasure
import Curvature.Registration.ProductIsometry.Smooth
import Curvature.Strategy.Selected.Restriction

/-!
# The normal product as an étale map of the closed product

For `st:fd152-4:scalar`. The product map F of a slab, restricted to `[0,s] × ℝ³`, is an étale
embedding onto the slab. Its differential is the push of the normal coordinates, up to both caps. A
function on the slab whose pullback has smooth local extensions is a smooth scalar.
-/

open Filter Module Set IsManifold Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Labels

open Bel (ChartPoint ChartSpace)
open Harmonic (X)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- In an extended chart an open set of points is the preimage of an open set of values. -/
theorem chart_open {O : Set M} (hO : IsOpen O) (a : M) :
    ∃ W : Set E, IsOpen W ∧ ∀ p ∈ (extChartAt I a).source, extChartAt I a p ∈ W ↔ p ∈ O := by
  let e := chartAt H a
  obtain ⟨W,hW,he⟩ := I.isClosedEmbedding.isInducing.isOpen_iff.mp
    (e.isOpen_image_source_inter hO)
  refine ⟨W,hW,fun p hp => ?_⟩
  rw [extChartAt_source] at hp
  have h : extChartAt I a p ∈ W ↔ e p ∈ e '' (e.source ∩ O) := by
    rw [← he]
    rfl
  rw [h]
  refine ⟨?_,fun hO => ⟨p,⟨hp,hO⟩,rfl⟩⟩
  rintro ⟨q,⟨hq,hO⟩,h⟩
  exact e.injOn hq hp h ▸ hO

variable [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M} {s : ℝ}
    {h₀ : 0 < s} (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)

include P

omit [IsManifold I ∞ M] in
/-- A function on the slab whose pullback has smooth local extensions is smooth. -/
theorem scalar_of_labels {φ : ChartPoint → ℝ} (hφ : Slab.Smooth (Icc 0 s) φ) {ψ : M → ℝ}
    (h : ∀ z ∈ slab s, ψ (F z) = φ z) : SmoothScalar I ψ := by
  intro p a hp
  obtain ⟨⟨r,x⟩,rfl⟩ := P.onto p
  have hz : ((r:ℝ),x) ∈ slab s := ⟨r.property,mem_univ _⟩
  obtain ⟨R,hR⟩ := P.chart ident ident_mem r r.property x (mem_univ x) a hp
  replace hR : ((r:ℝ),x) ∈ R.D := hR
  obtain ⟨U,G,hU,hzU,hG,he⟩ := Slab.germ_iff.mp (hφ _ hz)
  have hD : IsOpen (R.D ∩ U) := R.isOpen.inter hU
  have hi := R.invertible ((r:ℝ),x) ⟨⟨r.property,mem_univ x⟩,hR⟩
  have hdim : finrank ℝ (ℝ × X) = finrank ℝ E := by
    rw [P.dimension,finrank_prod,finrank_self,P.spatial]
  let L := LinearEquiv.ofBijective (fderiv ℝ R.f ((r:ℝ),x)).toLinearMap hi.bijective
  obtain ⟨e,hf,hze,hs,-,hinv⟩ := smoothLocalInverse_of_linearEquiv hD ⟨hR,hzU⟩
    (R.smooth.mono inter_subset_left) (by simp) (L := L) rfl
  have hq : IsOpen {q : Time.Domain.closedInterval h₀ × X | ((q.1:ℝ),q.2) ∈ e.source} :=
    e.open_source.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let O : Set M := (fun q : Time.Domain.closedInterval h₀ × X => F (q.1,q.2)) ''
    {q | ((q.1:ℝ),q.2) ∈ e.source}
  have hO : IsOpen O := (P.embedding.toHomeomorphOfSurjective P.onto).isOpenMap _ hq
  obtain ⟨W,hW,hWO⟩ := chart_open (I := I) hO a
  have hv : R.f ((r:ℝ),x) = extChartAt I a (F (r,x)) := R.agrees r r.property x (mem_univ x) hR
  refine ⟨G ∘ e.symm,e.target ∩ W,e.open_target.inter hW,⟨?_,?_⟩,?_,?_⟩
  · have h₁ := e.map_source hze
    rwa [hf,hv] at h₁
  · exact (hWO _ hp).mpr ⟨(r,x),hze,rfl⟩
  · exact hG.comp (hinv.mono inter_subset_left) fun y hy => (hs (e.map_target hy.1)).2
  · rintro p' hp' ⟨-,hp''⟩
    obtain ⟨⟨r',x'⟩,hq',rfl⟩ := (hWO _ hp').mp hp''
    have hq'' : ((r':ℝ),x') ∈ e.source := hq'
    have h₁ : extChartAt I a (F (r',x')) = e ((r':ℝ),x') := by
      rw [hf]
      exact (R.agrees r' r'.property x' (mem_univ x') (hs hq'').1).symm
    have hz' : ((r':ℝ),x') ∈ slab s := ⟨r'.property,mem_univ _⟩
    change G (e.symm (extChartAt I a (F (r',x')))) = ψ (F (r',x'))
    rw [h₁,e.left_inv hq'',he ⟨hz',(hs hq'').2⟩]
    exact (h _ hz').symm

omit [IsManifold I ∞ M] in
theorem map_extensions :
    HasChartExtensions A I (F ∘ (incl : Time.Domain.closedInterval h₀ × X → ChartPoint)) := by
  intro q a b hq hb
  obtain ⟨R,hR⟩ := P.chart ident ident_mem q.1 q.1.property q.2 (mem_univ q.2) b hb
  refine ⟨R.f ∘ bwd a,bwd a ⁻¹' R.D,R.isOpen.preimage (bwd_smooth a).continuous,?_,
    R.smooth.comp (bwd_smooth a).contDiffOn (mapsTo_preimage _ _),fun z hz hW => ?_,
    fun z hz hW => ?_⟩
  · rw [mem_preimage,bwd_chart hq]
    exact hR
  · rw [mem_preimage,bwd_chart hz] at hW
    exact R.maps z.1 z.1.property z.2 (mem_univ z.2) hW
  · rw [mem_preimage,bwd_chart hz] at hW
    rw [Function.comp_apply,bwd_chart hz]
    exact R.agrees z.1 z.1.property z.2 (mem_univ z.2) hW

omit [IsManifold I ∞ M] in
theorem map_embedding : Topology.IsEmbedding
    (F ∘ (incl : Time.Domain.closedInterval h₀ × X → ChartPoint)) := P.embedding

theorem map_smooth :
    ContMDiff A I ∞ (F ∘ (incl : Time.Domain.closedInterval h₀ × X → ChartPoint)) :=
  (map_extensions P).smooth_of_continuous P.embedding.continuous

/-- The differential of the product map is the push of the normal coordinates. -/
theorem map_deriv (q : Time.Domain.closedInterval h₀ × X) (v : TangentSpace A q) :
    mfderiv A I (F ∘ incl) q v = push I g t F (incl q) (dι q v) := by
  have hb := mem_extChartAt_source (I := I) (F (incl q))
  have ha := mem_extChartAt_source (I := A) q
  obtain ⟨R,hR⟩ := P.chart ident ident_mem q.1 q.1.property q.2 (mem_univ q.2) _ hb
  have hz : incl q ∈ slab s := ⟨q.1.property,mem_univ _⟩
  refine (chartD_invertible I hb).injective ?_
  have h₁ := push_chart P R hz hR (dι q v)
  refine Eq.trans ?_ h₁.symm
  have he : extChartAt I (F (incl q)) ∘ (F ∘ incl) =ᶠ[𝓝 q] R.f ∘ incl := by
    filter_upwards [(R.isOpen.preimage incl_continuous).mem_nhds
      (show q ∈ incl ⁻¹' R.D from hR)] with y hy
    exact (R.agrees y.1 y.1.property y.2 (mem_univ y.2) hy).symm
  have hd := he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,E))
  have hF := (map_smooth P).mdifferentiable (by simp) q
  have hα : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I (F (incl q))) (F (incl q)) :=
    mdifferentiableAt_extChartAt (mem_chart_source H _)
  have hR' : MDifferentiableAt 𝓘(ℝ,ChartPoint) 𝓘(ℝ,E) R.f (incl q) :=
    ((R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_comp q hα hF,mfderiv_comp q hR' (incl_mdifferentiable q).mdifferentiableAt,
    mfderiv_eq_fderiv] at hd
  exact DFunLike.congr_fun hd v

/-- The product map of the closed product is étale. -/
theorem map_etale : ProductSlab.Etale A I
    (F ∘ (incl : Time.Domain.closedInterval h₀ × X → ChartPoint)) where
  dim := by
    rw [P.dimension]
    change finrank ℝ (ℝ × X) = 4
    rw [finrank_prod,finrank_self,P.spatial]
  smooth := map_smooth P
  extensions := map_extensions P
  invertible q := by
    have hz : incl q ∈ slab s := ⟨q.1.property,mem_univ _⟩
    have hb : Function.Bijective (mfderiv A I (F ∘ incl) q) := by
      rw [show ⇑(mfderiv A I (F ∘ incl) q) = push I g t F (incl q) ∘ dι q from
        funext fun v => map_deriv P q v]
      exact (push_bijective P hz).comp (incl_invertible q).bijective
    let e : ChartPoint ≃ₗ[ℝ] E := LinearEquiv.ofBijective (mfderiv A I (F ∘ incl) q).toLinearMap hb
    exact ⟨(e.toContinuousLinearEquiv : ChartPoint ≃L[ℝ] E),rfl⟩

end Curvature.Optical.Lapse.Labels
