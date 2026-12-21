import Curvature.Registration.SegmentJet
import Curvature.Registration.HitHeight.Basic
import Curvature.Registration.CoreRegion.Speed
import Curvature.Geometry.Levels

/-!
# Uniqueness of the source hit

For `st:P0-match:causal:local`, the tangential derivatives at an
initial point agree by differentiation of the label identities. The
given normal identities determine the full initial jet. Propagate
it over the shorter segment and use strict increase on the longer one.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf)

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
    {e e' : OpenPartialHomeomorph M M'} {a b s r r' : ℝ} {x : D.M}

include d in
omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] [T2Space M'] [SecondCountableTopology M'] in
theorem initial_jet (hd : d.Smooth) (he : Match I I' g g' t t' ι ι' a e)
    (he' : Match I I' g g' t t' ι ι' a e') (hx : ι x ∈ e.source) (hx' : ι x ∈ e'.source) :
    SameJet I I' e e' (ι x) := by
  obtain ⟨hι,_,hi,_⟩ := d.initial_embedding
  have hv := hι.mdifferentiable (by simp) x
  have hl : e ∘ ι =ᶠ[𝓝 x] e' ∘ ι := by
    filter_upwards [hv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx),
      hv.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hx')] with y hy hy'
    exact (he.labels y hy).trans (he'.labels y hy').symm
  have hl' := hl.mfderiv_eq (I := S) (I' := I')
  rw [mfderiv_comp _ (he.isometry.differentiable hx) hv,
    mfderiv_comp _ (he'.isometry.differentiable hx') hv] at hl'
  have ht := d.space.slab.timelike (ι x)
  have heq := d.space.slab.metric.toSmoothMetric.level_tangent hd hv (hi x)
    (by rw [d.space.slab.spatial,d.space.slab.dimension]) d.initial_clock ht
  refine ⟨(he.labels x hx).trans (he'.labels x hx').symm,?_⟩
  ext1 v
  let c := mvfderiv I t (ι x) v
  let z := v - c • normalVelocity I g t (ι x)
  have hz : z ∈ LinearMap.range (mfderiv S I ι x).toLinearMap := by
    rw [heq]
    change mvfderiv I t (ι x) (v - c • normalVelocity I g t (ι x)) = 0
    rw [map_sub,map_smul,d.space.slab.metric.normalVelocity_clock ht,smul_eq_mul,mul_one]
    exact sub_self _
  obtain ⟨u,hu⟩ := hz
  have hsplit : v = mfderiv S I ι x u + (c * lapse I g t (ι x)) • normal I g t (ι x) := by
    change mfderiv S I ι x u = z at hu
    rw [hu,mul_smul]
    exact (sub_add_cancel _ _).symm
  have htan : mfderiv I I' e (ι x) (mfderiv S I ι x u) =
      mfderiv I I' e' (ι x) (mfderiv S I ι x u) := DFunLike.congr_fun hl' u
  rw [hsplit,map_add,map_add,map_smul,map_smul]
  have hnorm := (he.normal x hx).trans (he'.normal x hx').symm
  exact congrArg₂ (fun a b : E' => a + (c * lapse I g t (ι x)) • b) htan hnorm

include d d' in
theorem match_agreement (hd : d.Smooth) (he : Match I I' g g' t t' ι ι' a e)
    (he' : Match I I' g g' t t' ι ι' a e') (hr : 0 ≤ r) (hJ : Icc 0 r ⊆ J.carrier)
    (hseg : ∀ v ∈ Icc 0 r, F (v,x) ∈ e.source) (hseg' : ∀ v ∈ Icc 0 r, F (v,x) ∈ e'.source) :
    ∀ v ∈ Icc 0 r, SameJet I I' e e' (F (v,x)) := by
  refine segment_jet d.space.slab.metric.toSmoothMetric d'.space.slab.metric.toSmoothMetric
    (d.space.slab.dimension.trans d'.space.slab.dimension.symm) he.isometry he'.isometry hr
    ((d.product.curve_continuous x).mono hJ) (fun _ hv => hseg _ hv) (fun _ hv => hseg' _ hv) ?_
  have h := hseg 0 (left_mem_Icc.mpr hr)
  have h' := hseg' 0 (left_mem_Icc.mpr hr)
  rw [d.initial] at h h' ⊢
  exact initial_jet d hd he he' h h'

section

variable {d d'}

private theorem OneHit.unique_of_le (h : OneHit d d' a b s x r) (hd : d.Smooth)
    (hJ : Icc (0:ℝ) b ⊆ J.carrier) (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1)
    (h' : OneHit d d' a b s x r') (hle : r ≤ r') : r = r' := by
  obtain ⟨hr,e,he,hs,hf⟩ := h
  obtain ⟨hr',e',he',hs',hf'⟩ := h'
  have hj := (Icc_subset_Icc_right hr'.2.le).trans hJ
  have hm := (clock_segment d d' he' hu hr'.1.le hj hs').2.1
  have hh := match_agreement d d' hd he he' hr.1.le
    ((Icc_subset_Icc_right hle).trans hj) hs
    (fun v hv => hs' v (Icc_subset_Icc_right hle hv)) r (right_mem_Icc.mpr hr.1.le)
  exact hm.injOn ⟨hr.1.le,hle⟩ (right_mem_Icc.mpr hr'.1.le)
    ((congrArg t' hh.1.symm).trans (hf.trans hf'.symm))

theorem OneHit.unique (h : OneHit d d' a b s x r) (hd : d.Smooth)
    (hJ : Icc (0:ℝ) b ⊆ J.carrier) (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1)
    (h' : OneHit d d' a b s x r') : r = r' := by
  rcases le_total r r' with hle|hle
  · exact h.unique_of_le hd hJ hu h' hle
  · exact (h'.unique_of_le hd hJ hu h hle).symm

theorem OneHit.eq_height (h : OneHit d d' a b s x r) (hd : d.Smooth)
    (hJ : Icc (0:ℝ) b ⊆ J.carrier) (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1) :
    r = height d d' a b s x :=
  h.unique hd hJ hu (height_spec d d' ⟨r,h⟩)

end

theorem height_witness (hd : d.Smooth) (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1) (hs : s ∈ J'.carrier)
    (hh : Hit I I' g g' t t' ι ι' F F' a b s x) :
    let r := height d d' a b s x
    r ∈ Ioo 0 b ∧ ∃ y : D.M, ∃ e : OpenPartialHomeomorph M M',
      Match I I' g g' t t' ι ι' a e ∧
      (∀ v ∈ Icc 0 r, F (v,x) ∈ e.source) ∧ (∀ v ∈ Icc 0 s, F' (v,y) ∈ e.target) ∧
      e (F (r,x)) = F' (s,y) := by
  obtain ⟨r,hr,y,e,he,hseg,hseg',hF⟩ := hh
  have h : OneHit d d' a b s x r := ⟨hr,e,he,hseg,by rw [hF,d'.product.level s hs]⟩
  dsimp only
  rw [← h.eq_height hd hJ hu]
  exact ⟨hr,y,e,he,hseg,hseg',hF⟩

theorem height_le (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1)
    (hn : ∀ v ∈ Icc (0:ℝ) b, ∀ x, d.product.rate x v ≤ 1)
    (hs : s ∈ J'.carrier) (hh : Hit I I' g g' t t' ι ι' F F' a b s x) :
    height d d' a b s x ≤ s + d.lapseDeficit b x := by
  let r := height d d' a b s x
  obtain ⟨hr,e,he,hseg,hf⟩ := height_hit d d' hs hh
  have hj := (Icc_subset_Icc_right hr.2.le).trans hJ
  have h₁ := (clock_segment d d' he hu hr.1.le hj hseg).2.2
  rw [hf,d.rate_integral_eq hr.1.le hj] at h₁
  have h₂ : d.lapseDeficit r x ≤ d.lapseDeficit b x :=
    Einstein.integral_prefix hr.2.le
      (continuousOn_const.sub ((d.product.rate_positive d.space x).continuous.mono hJ))
      (fun v hv => sub_nonneg.mpr (hn v hv x))
  exact sub_le_iff_le_add.mp (le_trans (sub_le_sub_left h₂ r) h₁)

end Curvature.Registration.WaveHit
