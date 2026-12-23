import Curvature.Optical.HessianProjection.AngleDivergence
import Curvature.Optical.PhaseSlab.Regular

/-!
# Functions of class C^m on relatively open subsets of the slab

For `st:fm144-1:spatial-operator`. The class `C^m(Ω)` for a relatively open subset `Ω` of the slab
is taken in the slab charts, with one-sided derivatives at the included time faces. The slice
differential of such a function is the restriction of the slab differential, and it is continuous
on `Ω` for `m ≥ 1`.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Slab (side coord)
open Chart (Form Lin)

variable {J : Time.Domain} {E M F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {Ω : Set (ℝ × M)} {m : ℕ}
    {f f' : ℝ × M → F} {p : ℝ × M}

local notation "𝓢" => 𝓘(ℝ,E)

/-- `Ω` is relatively open in the slab. -/
def RelOpen (J : Time.Domain) (Ω : Set (ℝ × M)) : Prop :=
  ∃ W : Set (ℝ × M), IsOpen W ∧ Ω = space J M ∩ W

/-- Functions of class `C^m` on `Ω`, in the slab charts and up to the included time faces. -/
def RegularOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (J : Time.Domain) (m : ℕ) (f : ℝ × M → F) (Ω : Set (ℝ × M)) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M,
    ContDiffOn ℝ m (coord χ f) (region J χ ∩ {z | (z.1,χ.symm z.2) ∈ Ω})

theorem regular_of_smooth (hf : SmoothFunction J E f) (m : ℕ) (Ω : Set (ℝ × M)) :
    RegularOn E J m f Ω := fun χ hχ =>
  ((hf χ hχ).of_le (by exact_mod_cast le_top)).mono inter_subset_left

theorem RegularOn.comp_linear (hf : RegularOn E J m f Ω) (L : F →L[ℝ] F') :
    RegularOn E J m (fun q => L (f q)) Ω := fun χ hχ => L.contDiff.comp_contDiffOn (hf χ hχ)

theorem RegularOn.add (hf : RegularOn E J m f Ω) (hf' : RegularOn E J m f' Ω) :
    RegularOn E J m (fun q => f q + f' q) Ω := fun χ hχ => (hf χ hχ).add (hf' χ hχ)

theorem RegularOn.smul {a : ℝ × M → ℝ} (ha : RegularOn E J m a Ω) (hf : RegularOn E J m f Ω) :
    RegularOn E J m (fun q => a q • f q) Ω := fun χ hχ => (ha χ hχ).smul (hf χ hχ)

theorem RegularOn.inv {a : ℝ × M → ℝ} (ha : RegularOn E J m a Ω) (h : ∀ q ∈ Ω, a q ≠ 0) :
    RegularOn E J m (fun q => (a q)⁻¹) Ω := fun χ hχ => (ha χ hχ).inv fun _ hz => h _ hz.2

theorem RegularOn.congr (hf : RegularOn E J m f Ω) (h : ∀ q ∈ Ω, f' q = f q) :
    RegularOn E J m f' Ω := fun χ hχ => (hf χ hχ).congr fun _ hz => h _ hz.2

section Point

variable (hΩ : RelOpen J Ω) (hp : p ∈ Ω)
include hΩ hp

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem RelOpen.time : p.1 ∈ J.carrier := by
  obtain ⟨W,-,rfl⟩ := hΩ
  exact hp.1.1

variable {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hx : p.2 ∈ χ.source)
include hx

omit [NormedSpace ℝ E] [ChartedSpace E M] in
/-- Near a point of `Ω` the chart domain of `Ω` fills the slab. -/
theorem RelOpen.near : region J χ ∩ {z | (z.1,χ.symm z.2) ∈ Ω} ∈
    𝓝[side J.carrier E] (coords χ p) := by
  obtain ⟨W,hW,rfl⟩ := hΩ
  have hy : (coords χ p).2 ∈ χ.target := χ.map_source hx
  have h₀ : χ.symm (χ p.2) = p.2 := χ.left_inv hx
  have hc : ContinuousAt (fun w : ℝ × E => (w.1,χ.symm w.2)) (coords χ p) :=
    continuousAt_fst.prodMk ((χ.continuousAt_symm hy).comp continuousAt_snd)
  have h₁ : ∀ᶠ w in 𝓝 (coords χ p), (w.1,χ.symm w.2) ∈ W :=
    hc.eventually (hW.mem_nhds (by
      change (p.1,χ.symm (χ p.2)) ∈ W
      rw [h₀]
      exact hp.2))
  have h₂ : ∀ᶠ w : ℝ × E in 𝓝 (coords χ p), w.2 ∈ χ.target :=
    continuousAt_snd.eventually (χ.open_target.mem_nhds hy)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h₁,
    mem_nhdsWithin_of_mem_nhds h₂] with w hw hw₁ hw₂
  exact ⟨⟨hw,mem_univ _,hw₂⟩,⟨hw.1,mem_univ _⟩,hw₁⟩

include hχ

theorem RegularOn.within (hf : RegularOn E J m f Ω) :
    ContDiffWithinAt ℝ m (coord χ f) (side J.carrier E) (coords χ p) := by
  have hz : coords χ p ∈ region J χ ∩ {z | (z.1,χ.symm z.2) ∈ Ω} := by
    refine ⟨mem_region.mpr ⟨hΩ.time hp,χ.map_source hx⟩,?_⟩
    change (p.1,χ.symm (χ p.2)) ∈ Ω
    rw [χ.left_inv hx]
    exact hp
  exact (hf χ hχ _ hz).mono_of_mem_nhdsWithin (hΩ.near hp hx)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Two charts give the same slab differential of a function which is `C¹` near the point. -/
theorem RegularOn.diff_chart (hf : RegularOn E J m f Ω) (hm : 1 ≤ m) (X : ℝ × E) : diff J f p X =
    fderivWithin ℝ (coord χ f) (side J.carrier E) (coords χ p) (frame χ p X) := by
  let ρ := preferred (E := E) p
  have hρ : ρ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas p
  have hy : p.2 ∈ ρ.source := preferred_source p
  have hq : p.1 ∈ J.carrier := hΩ.time hp
  have hc : Slab.change ρ χ (coords ρ p) = coords χ p := Slab.change_at hy p.1 χ
  have hz : ρ p.2 ∈ ρ.target ∩ ρ.symm ⁻¹' χ.source := Slab.overlap hy hx
  have hs : coords ρ p ∈ side J.carrier E := ⟨hq,mem_univ _⟩
  have ho : (univ : Set ℝ) ×ˢ (ρ.target ∩ ρ.symm ⁻¹' χ.source) ∈ 𝓝 (coords ρ p) :=
    (isOpen_univ.prod (ρ.isOpen_inter_preimage_symm χ.open_source)).mem_nhds ⟨mem_univ _,hz⟩
  have h₁ : coord ρ f =ᶠ[𝓝[side J.carrier E] (coords ρ p)] coord χ f ∘ Slab.change ρ χ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ho] with w hw using coord_change f hw.2.2
  have hd : DifferentiableWithinAt ℝ (Slab.change ρ χ) (side J.carrier E) (coords ρ p) := by
    have h : DifferentiableAt ℝ (χ ∘ ρ.symm) (coords ρ p).2 :=
      ((Slab.transition hρ hχ).contDiffAt
        ((ρ.isOpen_inter_preimage_symm χ.open_source).mem_nhds hz)).differentiableAt (by simp)
    exact (differentiableAt_fst.prodMk (h.comp _ differentiableAt_snd)).differentiableWithinAt
  have hg : DifferentiableWithinAt ℝ (coord χ f) (side J.carrier E)
      (Slab.change ρ χ (coords ρ p)) := by
    rw [hc]
    exact (hf.within hΩ hp hχ hx).differentiableWithinAt (by exact_mod_cast (by omega : m ≠ 0))
  have hu := side_unique J E _ hs
  have h₂ := h₁.fderivWithin_eq_of_mem (𝕜 := ℝ) hs
  have h₃ := fderivWithin_comp (coords ρ p) hg hd (Slab.change_maps J.carrier ρ χ) hu
  have h₄ := transition_frame hρ hχ hq hy hx X
  rw [frame_preferred] at h₄
  change fderivWithin ℝ (coord ρ f) (side J.carrier E) (coords ρ p) X = _
  rw [h₂,h₃,ContinuousLinearMap.comp_apply,hc,h₄]

omit hχ hx in
/-- The restriction to the slice is differentiable, with the restricted differential. -/
theorem RegularOn.slice (hf : RegularOn E J m f Ω) (hm : 1 ≤ m) :
    HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,F) (fun x => f (p.1,x)) p.2
      ((diff J f p).comp (.inr ℝ ℝ E)) := by
  let ρ := chartAt E p.2
  have hy : p.2 ∈ ρ.source := mem_chart_source E p.2
  have hd : HasFDerivWithinAt (coord ρ f) (diff J f p) (side J.carrier E) (coords ρ p) :=
    ((hf.within hΩ hp (chart_mem_maximalAtlas p.2) hy).differentiableWithinAt
      (by exact_mod_cast (by omega : m ≠ 0))).hasFDerivWithinAt
  have hi : HasFDerivWithinAt (fun y : E => (p.1,y)) (.inr ℝ ℝ E) univ (ρ p.2) :=
    (hasFDerivAt_prodMk_right p.1 (ρ p.2)).hasFDerivWithinAt
  have hr : HasFDerivWithinAt (fun y => coord ρ f (p.1,y)) ((diff J f p).comp (.inr ℝ ℝ E))
      univ (ρ p.2) := hd.comp (ρ p.2) hi fun y _ => ⟨hΩ.time hp,mem_univ _⟩
  refine ⟨?_,?_⟩
  · have h₁ : ContinuousAt (fun x => coord ρ f (p.1,ρ x)) p.2 :=
      (hr.continuousWithinAt.continuousAt univ_mem).comp (ρ.continuousAt hy)
    refine h₁.congr ?_
    filter_upwards [ρ.open_source.mem_nhds hy] with x hx
    exact congrArg (fun y => f (p.1,y)) (ρ.left_inv hx)
  · have h₂ : range 𝓘(ℝ,E) = univ := by simp
    rw [h₂]
    exact hr

end Point

section Continuity

variable (hΩ : RelOpen J Ω)
include hΩ

omit [NormedSpace ℝ E] [ChartedSpace E M] [NormedSpace ℝ F] in
variable (E) in
/-- A function on `Ω` which is given near every point by a continuous function in a chart. -/
private theorem continuous_charts {g : ℝ × M → F} (h : ∀ p ∈ Ω, ∃ χ : OpenPartialHomeomorph M E,
    p.2 ∈ χ.source ∧ ∃ G : ℝ × E → F, ContinuousWithinAt G (side J.carrier E) (coords χ p) ∧
      ∀ q ∈ Ω, q.2 ∈ χ.source → g q = G (coords χ q)) : ContinuousOn g Ω := by
  intro p hp
  obtain ⟨χ,hx,G,hG,he⟩ := h p hp
  have hc : ContinuousAt (coords χ) p := continuousAt_fst.prodMk
    ((χ.continuousAt hx).comp continuousAt_snd)
  have hn : (univ : Set ℝ) ×ˢ χ.source ∈ 𝓝 p :=
    (isOpen_univ.prod χ.open_source).mem_nhds ⟨mem_univ _,hx⟩
  have hm : MapsTo (coords χ) (Ω ∩ univ ×ˢ χ.source) (side J.carrier E) :=
    fun q hq => ⟨hΩ.time hq.1,mem_univ _⟩
  have h₁ : ContinuousWithinAt (G ∘ coords χ) (Ω ∩ univ ×ˢ χ.source) p :=
    hG.comp hc.continuousWithinAt hm
  exact (h₁.congr (fun q hq => he q hq.1 hq.2.2) (he p hp hx)).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ hn)

variable [IsManifold 𝓘(ℝ,E) ∞ M] (hf : RegularOn E J m f Ω)
include hf

theorem RegularOn.continuousOn : ContinuousOn f Ω :=
  continuous_charts E hΩ fun p hp => ⟨chartAt E p.2,mem_chart_source E p.2,_,
    (hf.within hΩ hp (chart_mem_maximalAtlas p.2) (mem_chart_source E p.2)).continuousWithinAt,
      fun _ _ hx => (coord_apply hx f).symm⟩

/-- Derivatives along smooth fields are continuous on `Ω`. -/
theorem RegularOn.diff_continuous (hm : 1 ≤ m) {Y : ℝ × M → ℝ × E} (hY : SmoothVector J Y) :
    ContinuousOn (fun q => diff J f q (Y q)) Ω := by
  refine continuous_charts E hΩ fun p hp => ?_
  let χ := chartAt E p.2
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas p.2
  have hx : p.2 ∈ χ.source := mem_chart_source E p.2
  have hs : coords χ p ∈ side J.carrier E := ⟨hΩ.time hp,mem_univ _⟩
  have h₁ : ContinuousWithinAt (fderivWithin ℝ (coord χ f) (side J.carrier E))
      (side J.carrier E) (coords χ p) :=
    ((hf.within hΩ hp hχ hx).fderivWithin_right (m := 0) (side_unique J E)
      (by exact_mod_cast hm) hs).continuousWithinAt
  have h₂ : ContinuousWithinAt (rep χ Y) (side J.carrier E) (coords χ p) :=
    ((hY χ hχ).continuousOn _ (mem_region.mpr ⟨hΩ.time hp,χ.map_source hx⟩)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((isOpen_univ.prod χ.open_target).mem_nhds
        ⟨mem_univ _,χ.map_source hx⟩))
  refine ⟨χ,hx,_,h₁.clm_apply h₂,fun q hq hy => ?_⟩
  rw [hf.diff_chart hΩ hq hχ hy hm,rep_coords hy]

end Continuity

/-! ### Rules for the differential -/

section Rules

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A derivative within the slab in the preferred chart is the slab differential. -/
theorem diff_of_has {L : Lin (ℝ × E) F} (hp : p.1 ∈ J.carrier)
    (h : HasFDerivWithinAt (coord (preferred (E := E) p) f) L (side J.carrier E)
      (coords (preferred p) p)) : diff J f p = L :=
  h.fderivWithin (side_unique J E _ ⟨hp,mem_univ _⟩)

variable (hΩ : RelOpen J Ω) (hp : p ∈ Ω)
include hΩ hp

theorem RegularOn.hasDiff (hf : RegularOn E J m f Ω) (hm : 1 ≤ m) :
    HasFDerivWithinAt (coord (preferred (E := E) p) f) (diff J f p) (side J.carrier E)
      (coords (preferred p) p) :=
  ((hf.within hΩ hp (preferred_atlas p) (preferred_source p)).differentiableWithinAt
    (by exact_mod_cast (by omega : m ≠ 0))).hasFDerivWithinAt

theorem RegularOn.diff_linear (hf : RegularOn E J m f Ω) (hm : 1 ≤ m) (L : F →L[ℝ] F') :
    diff (E := E) J (fun q => L (f q)) p = L.comp (diff J f p) :=
  diff_of_has (hΩ.time hp) (L.hasFDerivAt.comp_hasFDerivWithinAt _ (hf.hasDiff hΩ hp hm))

theorem RegularOn.diff_add (hf : RegularOn E J m f Ω) (hf' : RegularOn E J m f' Ω) (hm : 1 ≤ m) :
    diff (E := E) J (fun q => f q + f' q) p = diff J f p + diff J f' p :=
  diff_of_has (hΩ.time hp) ((hf.hasDiff hΩ hp hm).add (hf'.hasDiff hΩ hp hm))

theorem RegularOn.diff_smul {a : ℝ × M → ℝ} (ha : RegularOn E J m a Ω)
    (hf : RegularOn E J m f Ω) (hm : 1 ≤ m) (X : ℝ × E) :
    diff J (fun q => a q • f q) p X = a p • diff J f p X + diff J a p X • f p := by
  have h := (ha.hasDiff hΩ hp hm).smul (hf.hasDiff hΩ hp hm)
  have hx : p.2 ∈ (preferred (E := E) p).source := preferred_source p
  rw [diff_of_has (f := fun q => a q • f q) (hΩ.time hp) h,coord_apply hx,coord_apply hx]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The slab differential at a point of `Ω` depends only on the values on `Ω`. -/
theorem RelOpen.diff_congr (h : ∀ q ∈ Ω, f' q = f q) : diff (E := E) J f' p = diff J f p := by
  have hx : p.2 ∈ (preferred (E := E) p).source := preferred_source p
  refine EventuallyEq.fderivWithin_eq_of_mem (𝕜 := ℝ) ?_ ⟨hΩ.time hp,mem_univ _⟩
  filter_upwards [hΩ.near hp hx] with w hw using h _ hw.2

/-- The restriction to the slice is of class `C^m` near the point. -/
theorem RegularOn.slice_smooth (hf : RegularOn E J m f Ω) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) m (fun x => f (p.1,x)) p.2 := by
  let ρ := chartAt E p.2
  have hy : p.2 ∈ ρ.source := mem_chart_source E p.2
  have h₁ : ContDiffAt ℝ m (fun y => coord ρ f (p.1,y)) (ρ p.2) := by
    have h := (hf.within hΩ hp (chart_mem_maximalAtlas p.2) hy).comp (ρ p.2) (s := univ)
      (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
      (fun y _ => ⟨hΩ.time hp,mem_univ _⟩)
    exact contDiffWithinAt_univ.mp h
  have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) m ρ p.2 :=
    (contMDiffAt_of_mem_maximalAtlas (n := ∞) (chart_mem_maximalAtlas p.2) hy).of_le
      (by exact_mod_cast le_top)
  refine (h₁.contMDiffAt.comp p.2 h₂).congr_of_eventuallyEq ?_
  filter_upwards [ρ.open_source.mem_nhds hy] with x hx
  exact congrArg (fun y => f (p.1,y)) (ρ.left_inv hx).symm

/-- The derivative along the slice of the restriction to the slice. -/
theorem RegularOn.slice_derivative (hf : RegularOn E J m f Ω) (hm : 1 ≤ m) (v : E) :
    mvfderiv 𝓘(ℝ,E) (fun x => f (p.1,x)) p.2 v = diff J f p ((0:ℝ),v) := by
  rw [mvfderiv,(hf.slice hΩ hp hm).mfderiv]
  rfl

end Rules

/-- The slab itself is relatively open. -/
theorem relOpen_space : RelOpen J (space J M) := ⟨univ,isOpen_univ,(inter_univ _).symm⟩

end Curvature.Optical.Canonical
