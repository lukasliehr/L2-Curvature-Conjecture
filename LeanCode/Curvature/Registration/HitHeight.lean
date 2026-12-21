import Curvature.Registration.HitHeight.Coordinates
import Curvature.Registration.HitHeight.Unique

/-!
# Smooth dependence of the source hit

For Step 1 of `st:P0-match:causal:local`, invert the target clock
with the spatial coordinates fixed. Shrink the domain before inversion
so that every point gives a complete preceding source segment. By
uniqueness the local inverse computes the same height throughout the
neighbourhood. Registration is used only to provide the first hit.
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
    {e : OpenPartialHomeomorph M M'} {a b s r : ℝ} {x : D.M}

local notation "A" => 𝓘(ℝ,ℝ × X)
variable {χ : OpenPartialHomeomorph D.M X}

local notation "R" => 𝓘(ℝ,ℝ)

variable (hd : d.Smooth) (hd' : d'.Smooth) (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1)
include hd hd' hJ hu

private theorem local_height (hχ : χ ∈ maximalAtlas S ∞ D.M) (hx : x ∈ χ.source)
    (hr : r ∈ Ioo 0 b) (he : Match I I' g g' t t' ι ι' a e)
    (hseg : ∀ v ∈ Icc 0 r, F (v,x) ∈ e.source) (hclock : t' (e (F (r,x))) = s) :
    let H := fun z : ℝ × X => height d d' a b z.1 (χ.symm z.2)
    ContDiffAt ℝ ∞ H (s,χ x) ∧ ∀ᶠ z : ℝ × X in 𝓝 (s,χ x),
      H z ∈ Ioo 0 b ∧ (∀ v ∈ Icc 0 (H z), F (v,χ.symm z.2) ∈ e.source) ∧
        t' (e (F (H z,χ.symm z.2))) = z.1 := by
  intro H
  let f := fun z : ℝ × X => t' (e (F (z.1,χ.symm z.2)))
  let q := fun z : ℝ × X => (z.1,χ.symm z.2)
  have hc : ContinuousAt q (r,χ x) :=
    continuousAt_fst.prodMk ((χ.symm.continuousAt (χ.map_source hx)).comp
      (x := (r,χ x)) continuousAt_snd)
  have ht : Tendsto q (𝓝 (r,χ x)) (𝓝 (r,x)) := by
    simpa only [q,χ.left_inv hx] using hc.tendsto
  have htarget : ∀ᶠ z : ℝ × X in 𝓝 (r,χ x), z.2 ∈ χ.target :=
    continuousAt_snd.preimage_mem_nhds (χ.open_target.mem_nhds (χ.map_source hx))
  have hn : ∀ᶠ z : ℝ × X in 𝓝 (r,χ x), z.2 ∈ χ.target ∧ z.1 ∈ Ioo 0 b ∧
      ∀ v ∈ Icc 0 z.1, F (v,χ.symm z.2) ∈ e.source :=
    htarget.and (ht.eventually (segment_near d hJ e.open_source hr hseg))
  obtain ⟨U,hU,ho,hmem⟩ := mem_nhds_iff.mp hn
  have hf : ContDiffOn ℝ ∞ f U := by
    refine ho.contDiffOn_iff.mpr ?_
    rintro ⟨v,y⟩ hv
    obtain ⟨z,hz,rfl⟩ := χ.surjOn (show y ∈ χ.target from (hU hv).1)
    have hvr : v ∈ Ioo 0 b := (hU hv).2.1
    have hsrc : F (v,χ.symm (χ z)) ∈ e.source :=
      (hU hv).2.2 v (right_mem_Icc.mpr hvr.1.le)
    rw [χ.left_inv hz] at hsrc
    exact clock_smoothAt d d' hd hd' hJ hχ hz hvr he hsrc
  have hD := clock_nonzero d d' hd hd' hJ hu hχ hx hr he (hseg r (right_mem_Icc.mpr hr.1.le))
  obtain ⟨ψ,φ,hψ,hp,hsub,_,_,hφ,hi,_⟩ := Time.time_coordinate ho hmem hf hD
  have hy : (s,χ x) ∈ ψ.target := by
    have hm := ψ.map_source hp
    rw [hψ] at hm
    simpa only [f,χ.left_inv hx,hclock] using hm
  have hg : ∀ᶠ z : ℝ × X in 𝓝 (s,χ x), H z = φ z ∧ φ z ∈ Ioo 0 b ∧
      (∀ v ∈ Icc 0 (φ z), F (v,χ.symm z.2) ∈ e.source) ∧
        t' (e (F (φ z,χ.symm z.2))) = z.1 := by
    filter_upwards [ψ.open_target.mem_nhds hy] with z hz
    obtain ⟨h₁,h₂⟩ := hi z hz
    have hm := hU (hsub (ψ.map_target hz))
    rw [h₁] at hm
    have h : OneHit d d' a b z.1 (χ.symm z.2) (φ z) := ⟨hm.2.1,e,he,hm.2.2,h₂⟩
    exact ⟨(h.eq_height hd hJ hu).symm,hm.2.1,hm.2.2,h₂⟩
  refine ⟨(hφ.contDiffAt (ψ.open_target.mem_nhds hy)).congr_of_eventuallyEq
    (hg.mono fun _ h => h.1),?_⟩
  filter_upwards [hg] with z hz
  rw [hz.1]
  exact hz.2

/-- The specified witness continues to realize the height for all
nearby times and labels. It need only contain the source segment. -/
theorem match_height (hr : r ∈ Ioo 0 b) (he : Match I I' g g' t t' ι ι' a e)
    (hseg : ∀ v ∈ Icc 0 r, F (v,x) ∈ e.source) (hclock : t' (e (F (r,x))) = s) :
    let H := fun z : ℝ × D.M => height d d' a b z.1 z.2
    ContMDiffAt ((R).prod S) R ∞ H (s,x) ∧ ∀ᶠ z : ℝ × D.M in 𝓝 (s,x),
      H z ∈ Ioo 0 b ∧ (∀ v ∈ Icc 0 (H z), F (v,z.2) ∈ e.source) ∧ t' (e (F (H z,z.2))) = z.1 := by
  intro H
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas S ∞ D.M := chart_mem_maximalAtlas x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨hf,hnear⟩ := local_height d d' hd hd' hJ hu hχ hx hr he hseg hclock
  let q := fun z : ℝ × D.M => (z.1,χ z.2)
  have hq : ContMDiffAt ((R).prod S) A ∞ q (s,x) :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_of_mem_maximalAtlas hχ hx).comp
      (s,x) contMDiffAt_snd)
  have hq' : ∀ᶠ z : ℝ × D.M in 𝓝 (s,x), z.2 ∈ χ.source :=
    continuousAt_snd.preimage_mem_nhds (χ.open_source.mem_nhds hx)
  constructor
  · refine (hf.contMDiffAt.comp (s,x) hq).congr_of_eventuallyEq ?_
    filter_upwards [hq'] with z hz
    simp only [Function.comp_apply,H,q,χ.left_inv hz]
  · filter_upwards [hq',hq.continuousAt.tendsto.eventually hnear] with z hz hh
    simpa only [q,H,χ.left_inv hz] using hh

theorem height_smoothAt (h : OneHit d d' a b s x r) :
    ContMDiffAt ((R).prod S) R ∞ (fun z : ℝ × D.M => height d d' a b z.1 z.2) (s,x) := by
  obtain ⟨hr,e,he,hseg,hclock⟩ := h
  exact (match_height d d' hd hd' hJ hu hr he hseg hclock).1

theorem height_smooth (hs : s ∈ J'.carrier)
    (hh : ∀ x, Hit I I' g g' t t' ι ι' F F' a b s x) :
    ContMDiff S R ∞ (height d d' a b s) := by
  intro x
  have hi : ContMDiffAt S ((R).prod S) ∞ (fun y => (s,y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact (height_smoothAt d d' hd hd' hJ hu (height_hit d d' hs (hh x))).comp x hi

theorem height_germ (hs : s ∈ J'.carrier)
    (hh : Hit I I' g g' t t' ι ι' F F' a b s x) :
    ∃ e : OpenPartialHomeomorph M M', Match I I' g g' t t' ι ι' a e ∧
      ∀ᶠ y in 𝓝 x, F (height d d' a b s y,y) ∈ e.source ∧
        t' (e (F (height d d' a b s y,y))) = s := by
  obtain ⟨hr,e,he,hseg,hclock⟩ := height_hit d d' hs hh
  have hn := (match_height d d' hd hd' hJ hu hr he hseg hclock).2
  have ht : Tendsto (fun y => (s,y)) (𝓝 x) (𝓝 (s,x)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  refine ⟨e,he,?_⟩
  filter_upwards [ht.eventually hn] with y hy
  exact ⟨hy.2.1 _ (right_mem_Icc.mpr hy.1.1.le),hy.2.2⟩

end Curvature.Registration.WaveHit
