import Curvature.Registration.HitLabels.Tube
import Curvature.Registration.HitHeight.Coordinates

/-!
# Matching the labels and both product metrics

Step 3 of `st:P0-match:causal:local`. At each witness the transported
normal product equals the target product on a neighbourhood. Pull back
the local metric identity on that neighbourhood, first in product
coordinates and then on the given label manifold.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf ambient inLabels)
local notation "S" => 𝓘(ℝ,X)
variable {E E' H H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I' M'}
    {t : M → ℝ} {t' : M' → ℝ} {ι : D.M → M} {ι' : D.M → M'}
    {F : ℝ × D.M → M} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I' J' g' t' ι' F')
    {e : OpenPartialHomeomorph M M'} {a b s : ℝ} {K : Set D.M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold I' ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M'] in
private theorem pull_germ {V H₀ N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H₀] [TopologicalSpace N] [ChartedSpace H₀ N]
    {A : ModelWithCorners ℝ V H₀} {f : N → M} {f' : N → M'} {p : N}
    (he : Match I I' g g' t t' ι ι' a e) (hp : f p ∈ e.source)
    (hf : MDifferentiableAt A I f p) (h : e ∘ f =ᶠ[𝓝 p] f') :
    inducedField A I f g p = inducedField A I' f' g' p := by
  ext u v
  rw [inducedField_apply,inducedField_apply,he.isometry.metric _ hp,
    ← h.mfderiv_eq (I := A) (I' := I'),mfderiv_comp p (he.isometry.differentiable hp) hf,
    ← h.eq_of_nhds]
  rfl

variable {w : ℝ} {x : D.M} (h : Registered d d' a b w) (h' : Registered d' d a b w)
    (hd' : d'.Smooth)
    (htime : ∀ s ∈ Ioo (0:ℝ) w, ∀ x r, OneHit d d' a b s x r → r = s)

include h h' hd' htime

/-- This conclusion applies to every source witness of the prescribed time. -/
theorem match_labels (hs : s ∈ Ioo 0 w)
    (he : Match I I' g g' t t' ι ι' a e)
    (hseg : ∀ v ∈ Icc 0 s, F (v,x) ∈ e.source) (hend : t' (e (F (s,x))) = s) :
    e ∘ F =ᶠ[𝓝 (s,x)] F' ∧ lapse I g t (F (s,x)) = lapse I' g' t' (F' (s,x)) ∧
      ∀ v ∈ Icc 0 s, e (F (v,x)) = F' (v,x) := by
  obtain ⟨r,hr,U,ho,hx,H⟩ := clock_tube d d' h h' htime he hs hseg hend
  have H' {v : ℝ} {y : D.M} (hv : v ∈ Ioo 0 r) (hy : y ∈ U) :
      ∀ u ∈ Icc 0 v, e (F (u,y)) = F' (u,y) :=
    match_line d d' hd' he hv.1 ((Icc_subset_Icc_right (hv.2.trans hr.2).le).trans h.segment)
      (fun u hu => H y hy u ⟨hu.1,hu.2.trans_lt hv.2⟩)
  have heq := H' (show s ∈ Ioo 0 r from ⟨hs.1,hr.1⟩) hx
  refine ⟨?_,?_,heq⟩
  · have hm : Ioo (0:ℝ) r ×ˢ U ∈ 𝓝 (s,x) :=
      (isOpen_Ioo.prod ho).mem_nhds ⟨⟨hs.1,hr.1⟩,hx⟩
    filter_upwards [hm] with z hz
    exact H' hz.1 hz.2 z.1 (right_mem_Icc.mpr hz.1.1.le)
  · obtain ⟨hp,ht⟩ := H x hx s ⟨hs.1.le,hr.1⟩
    rw [← heq _ (right_mem_Icc.mpr hs.1.le)]
    exact (match_velocity d d' he hp ht).1

theorem product_germ (hs : s ∈ Ioo 0 w) (x : D.M) :
    ∃ e : OpenPartialHomeomorph M M', Match I I' g g' t t' ι ι' a e ∧ F (s,x) ∈ e.source ∧
      e ∘ F =ᶠ[𝓝 (s,x)] F' ∧ lapse I g t (F (s,x)) = lapse I' g' t' (F' (s,x)) := by
  obtain ⟨r,hr,y,e,he,hseg,_,hF⟩ := h.hit x s hs
  have hend : t' (e (F (r,x))) = s := by rw [hF,d'.product.level s (h'.mem hs)]
  have heq := htime s hs x r ⟨hr,e,he,hseg,hend⟩
  subst r
  obtain ⟨h₁,h₂,_⟩ := match_labels d d' h h' hd' htime hs he hseg hend
  exact ⟨e,he,hseg s (right_mem_Icc.mpr hs.1.le),h₁,h₂⟩

local notation "A" => 𝓘(ℝ,ℝ × X)

/-- The time row as well as the spatial rows in local product coordinates. -/
theorem open_chart_metrics (hd : d.Smooth) (hs : s ∈ Ioo 0 w)
    {χ : OpenPartialHomeomorph D.M X} (hχ : χ ∈ maximalAtlas S ∞ D.M) (hx : x ∈ χ.source) :
    inducedField A I (inLabels F χ) g (s,χ x) =
      inducedField A I' (inLabels F' χ) g' (s,χ x) := by
  obtain ⟨e,he,hp,heq,_⟩ := product_germ d d' h h' hd' htime hs x
  have h₀ : inLabels F χ (s,χ x) ∈ e.source := by simpa [inLabels,χ.left_inv hx] using hp
  have hr : s ∈ Ioo 0 b := ⟨hs.1,hs.2.trans h.width⟩
  refine pull_germ he h₀ ((product_smoothAt d hd h.segment hχ hx hr).mdifferentiableAt
    (by simp)) ?_
  have ht : Tendsto (fun z : ℝ × X => (z.1,χ.symm z.2)) (𝓝 (s,χ x)) (𝓝 (s,x)) := by
    have hc : ContinuousAt (fun z : ℝ × X => (z.1,χ.symm z.2)) (s,χ x) :=
      continuousAt_fst.prodMk_nhds
        ((χ.continuousAt_symm (χ.map_source hx)).tendsto.comp (continuousAt_snd (p := (s,χ x))).tendsto)
    simpa only [χ.left_inv hx] using hc.tendsto
  exact heq.comp_tendsto ht

/-- Common leaf metrics and lapse functions on the open time interval. -/
theorem open_products : ∀ s ∈ Ioo (0:ℝ) w,
    d.product.metric s = d'.product.metric s ∧
      ∀ x, lapse I g t (F (s,x)) = lapse I' g' t' (F' (s,x)) := by
  intro s hs
  have H (x : D.M) : d.product.metric s x = d'.product.metric s x ∧
      lapse I g t (F (s,x)) = lapse I' g' t' (F' (s,x)) := by
    obtain ⟨e,he,hp,heq,hl⟩ := product_germ d d' h h' hd' htime hs x
    have hf := (d.product.smooth s (h.mem hs)).mdifferentiable (by simp) x
    refine ⟨pull_germ (f := ambient F s) (f' := ambient F' s) he hp hf ?_,hl⟩
    exact heq.comp_tendsto ((continuous_const (y := s)).prodMk continuous_id).continuousAt
  exact ⟨funext fun x => (H x).1,fun x => (H x).2⟩

end Curvature.Registration.WaveHit
