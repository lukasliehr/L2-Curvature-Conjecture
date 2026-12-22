import Curvature.Optical.Flow.Bounded
import Curvature.Optical.NormalRays.Momentum.Regular

/-!
# Bounded flow on a time prefix

Lemma `st:fd119-1:prefix-flow`, for a closed or half-open interval from time zero.
At time t use the flow on the closed prefix `[0,(t+τ)/2]`. The prefix of a point contains
all nearby times, so uniqueness makes the forward and backward maps equal near this point to
those of one closed prefix, which have open smooth representatives.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The flow from time zero of a field on `I × E`, with the inverses of the slice maps. -/
structure PrefixFlow (I : Set ℝ) (Y : ℝ × E → E) (F G : ℝ × E → E) : Prop where
  smooth : Slab.Smooth I F
  inverse_smooth : Slab.Smooth I G
  solution : ∀ x, ∀ t ∈ I, HasDerivWithinAt (fun s => F (s,x)) (Y (t,F (t,x))) I t
  initial : ∀ x, F (0,x) = x
  left : ∀ t ∈ I, ∀ x, G (t,F (t,x)) = x
  right : ∀ t ∈ I, ∀ x, F (t,G (t,x)) = x
  unique : ∀ x (w : ℝ → E), w 0 = x → (∀ t ∈ I, HasDerivWithinAt w (Y (t,w t)) I t) →
    EqOn w (fun t => F (t,x)) I

namespace PrefixFlow

variable {I : Set ℝ} {Y : ℝ × E → E} {F G : ℝ × E → E} {t : ℝ}

/-- Each slice map is a diffeomorphism of the space. -/
def diffeo (h : PrefixFlow I Y F G) (ht : t ∈ I) : E ≃ₘ[ℝ] E where
  toFun x := F (t,x)
  invFun x := G (t,x)
  left_inv := h.left t ht
  right_inv := h.right t ht
  contMDiff_toFun := (h.smooth.spatial ht).contMDiff
  contMDiff_invFun := (h.inverse_smooth.spatial ht).contMDiff

theorem diffeo_apply (h : PrefixFlow I Y F G) (ht : t ∈ I) (x : E) :
    h.diffeo ht x = F (t,x) := rfl

theorem diffeo_symm_apply (h : PrefixFlow I Y F G) (ht : t ∈ I) (x : E) :
    (h.diffeo ht).symm x = G (t,x) := rfl

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × E → W}

/-- The derivative along an integral curve by the total differential within the slab. -/
theorem total (h : PrefixFlow I Y F G) (ht : t ∈ I) (x : E)
    (hf : DifferentiableWithinAt ℝ f (Slab.side I E) (t,F (t,x))) :
    HasDerivWithinAt (fun s => f (s,F (s,x)))
      (fderivWithin ℝ f (Slab.side I E) (t,F (t,x)) (1,Y (t,F (t,x)))) I t :=
  hf.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s,F (s,x))) (s := I) t
    ((hasDerivWithinAt_id t I).prodMk (h.solution x t ht)) fun _ hs => ⟨hs,mem_univ _⟩

/-- The derivative along an integral curve, `∂_tf + D_xf[Y]`. -/
theorem chain (h : PrefixFlow I Y F G) (hu : UniqueDiffOn ℝ I) (hf : Slab.Smooth I f)
    (ht : t ∈ I) (x : E) :
    HasDerivWithinAt (fun s => f (s,F (s,x)))
      (derivWithin (fun s => f (s,F (t,x))) I t +
        fderiv ℝ (fun y => f (t,y)) (F (t,x)) (Y (t,F (t,x)))) I t := by
  let p : ℝ × E := (t,F (t,x))
  have hp : p ∈ Slab.side I E := ⟨ht,mem_univ _⟩
  have hd := hf.smooth.differentiableOn (by simp) p hp
  have h1 := (hd.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s,F (t,x))) (s := I) t
    ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I (F (t,x))))
    fun _ hs => ⟨hs,mem_univ _⟩).derivWithin (hu t ht)
  have h2 := (hasFDerivWithinAt_univ.mp (hd.hasFDerivWithinAt.comp (f := fun y => (t,y))
    (s := univ) (F (t,x)) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (F (t,x))).hasFDerivWithinAt
    fun _ _ => ⟨ht,mem_univ _⟩)).fderiv
  refine (h.total ht x hd).congr_deriv ?_
  have he : ((1:ℝ),Y (t,F (t,x))) = (1,0) + (0,Y (t,F (t,x))) := by simp
  rw [he,map_add]
  exact congrArg₂ (· + ·) h1.symm (DFunLike.congr_fun h2 _).symm

end PrefixFlow

/-! ### Existence -/

namespace Prefix

variable {τ K : ℝ} {I : Set ℝ} {Y : ℝ × E → E}

/-- The end of the closed prefix used at time t. -/
def stop (τ t : ℝ) : ℝ := (t+τ)/2

variable (hτ : 0 < τ) (hI : I = Icc 0 τ ∨ I = Ico 0 τ)
include hτ hI

theorem zero_mem : (0:ℝ) ∈ I := by
  obtain rfl | rfl := hI
  exacts [⟨le_rfl,hτ.le⟩,⟨le_rfl,hτ⟩]

theorem stop_spec {t : ℝ} (ht : t ∈ I) : 0 < stop τ t ∧ Icc 0 (stop τ t) ⊆ I ∧
    t ∈ Icc 0 (stop τ t) ∧ ∀ᶠ s in 𝓝[I] t, s ∈ Icc 0 (stop τ t) := by
  have h0 : 0 ≤ t ∧ t ≤ τ := by
    obtain rfl | rfl := hI
    exacts [ht,⟨ht.1,ht.2.le⟩]
  have hp : 0 < stop τ t := by unfold stop; linarith
  have hs : t ≤ stop τ t := by unfold stop; linarith [h0.2]
  refine ⟨hp,fun s hs => ?_,⟨h0.1,hs⟩,?_⟩
  · obtain rfl | rfl := hI
    · exact ⟨hs.1,hs.2.trans (by unfold stop; linarith [h0.2])⟩
    · exact ⟨hs.1,hs.2.trans_lt (by unfold stop; linarith [ht.2])⟩
  · have hm : ∀ s ∈ I, 0 ≤ s ∧ s ≤ τ := fun s hs => by
      obtain rfl | rfl := hI
      exacts [hs,⟨hs.1,hs.2.le⟩]
    rcases h0.2.lt_or_eq with hlt | rfl
    · have hn : Iio (stop τ t) ∈ 𝓝 t := Iio_mem_nhds (by unfold stop; linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with s h1 h2
      exact ⟨(hm s h2).1,le_of_lt h1⟩
    · filter_upwards [self_mem_nhdsWithin] with s h2
      exact ⟨(hm s h2).1,(hm s h2).2.trans (by unfold stop; linarith)⟩

omit hτ hI in
theorem restrict_smooth {J : Set ℝ} (hY : Slab.Smooth I Y) (hJ : J ⊆ I) : Slab.Smooth J Y := by
  intro z hz
  obtain ⟨U,g,ho,hu,hg,he⟩ := hY z ⟨hJ hz.1,mem_univ _⟩
  exact ⟨U,g,ho,hu,hg,he.filter_mono (nhdsWithin_mono _ (prod_mono hJ Subset.rfl))⟩

omit hτ hI in
/-- Restriction of an integral curve to a shorter closed prefix. -/
theorem solution_mono {z : ℝ → E} {r : ℝ} (hr : 0 < r) (hJ : Icc 0 r ⊆ I)
    (hz : ∀ t ∈ I, HasDerivWithinAt z (Y (t,z t)) I t) :
    Solution (Slab.side (Icc 0 r) E) Y (Icc 0 r) z where
  nonempty := nonempty_Icc.mpr hr.le
  interval := ordConnected_Icc
  cont := fun t ht => ((hz t (hJ ht)).mono hJ).continuousWithinAt
  graph := fun _ ht => ⟨ht,mem_univ _⟩
  deriv := fun _ t ht => (hz t (hJ ht)).mono hJ

section Glue

variable {Z : ℝ → ℝ × ℝ × E → E}
    (hZ : ∀ r, 0 < r → Icc 0 r ⊆ I → BoundedFlow 0 r K Y (Z r))
include hZ

omit hτ hI in
theorem forward_eq {r r' t : ℝ} (hr : 0 < r) (hr' : 0 < r') (hJ : Icc 0 r ⊆ I)
    (hJ' : Icc 0 r' ⊆ I) (ht : t ∈ Icc 0 r) (ht' : t ∈ Icc 0 r') (x : E) :
    Z r (t,0,x) = Z r' (t,0,x) := by
  wlog hle : r ≤ r' generalizing r r' with H
  · exact (H hr' hr hJ' hJ ht' ht (le_of_not_ge hle)).symm
  have h0 : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
  have h0' : (0:ℝ) ∈ Icc 0 r' := ⟨le_rfl,hr'.le⟩
  have hs := (hZ r' hr' hJ').solution 0 h0' x
  have hs' : Solution (Slab.side (Icc 0 r) E) Y (Icc 0 r) (fun s => Z r' (s,0,x)) :=
    solution_mono hr (Icc_subset_Icc_right hle) hs.hasDerivWithinAt
  exact (hZ r hr hJ).unique 0 h0 x _ hs' ((hZ r' hr' hJ').initial 0 h0' x) ht

omit hτ hI in
theorem backward_eq {r r' t : ℝ} (hr : 0 < r) (hr' : 0 < r') (hJ : Icc 0 r ⊆ I)
    (hJ' : Icc 0 r' ⊆ I) (ht : t ∈ Icc 0 r) (ht' : t ∈ Icc 0 r') (y : E) :
    Z r (0,t,y) = Z r' (0,t,y) := by
  have h0 : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
  have h0' : (0:ℝ) ∈ Icc 0 r' := ⟨le_rfl,hr'.le⟩
  have h1 := (hZ r hr hJ).inverse h0 ht y
  rw [forward_eq hZ hr hr' hJ hJ' ht ht'] at h1
  have h2 := (hZ r' hr' hJ').inverse ht' h0' (Z r (0,t,y))
  rwa [h1,eq_comm] at h2

theorem glue : PrefixFlow I Y (fun p => Z (stop τ p.1) (p.1,0,p.2))
    (fun p => Z (stop τ p.1) (0,p.1,p.2)) := by
  have hs := fun (t : ℝ) (ht : t ∈ I) => stop_spec hτ hI ht
  have hz (t : ℝ) (ht : t ∈ I) := hZ _ (hs t ht).1 (hs t ht).2.1
  have h0 (t : ℝ) (ht : t ∈ I) : (0:ℝ) ∈ Icc 0 (stop τ t) := ⟨le_rfl,(hs t ht).1.le⟩
  refine ⟨?_,?_,fun x t ht => ?_,fun x => ?_,fun t ht x => ?_,fun t ht x => ?_,
    fun x w hw hd t ht => ?_⟩
  · rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain ⟨U,ho,hU,hf⟩ := (hz t ht).smooth
    have hc : ContDiff ℝ ∞ (fun p : ℝ × E => (p.1,(0:ℝ),p.2)) := by fun_prop
    refine ⟨_,fun p => Z (stop τ t) (p.1,0,p.2),ho.preimage hc.continuous,
      hU ⟨(hs t ht).2.2.1,h0 t ht,mem_univ _⟩,hf.comp hc.contDiffOn (mapsTo_preimage _ _),?_⟩
    have hn : ∀ᶠ p in 𝓝[Slab.side I E] (t,x), p.1 ∈ Icc 0 (stop τ t) :=
      (continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun p hp => hp.1)).eventually
        (hs t ht).2.2.2
    filter_upwards [hn,self_mem_nhdsWithin] with p h1 h2
    exact forward_eq hZ (hs t ht).1 (hs _ h2.1).1 (hs t ht).2.1 (hs _ h2.1).2.1 h1
      (hs _ h2.1).2.2.1 _
  · rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain ⟨U,ho,hU,hf⟩ := (hz t ht).smooth
    have hc : ContDiff ℝ ∞ (fun p : ℝ × E => ((0:ℝ),p.1,p.2)) := by fun_prop
    refine ⟨_,fun p => Z (stop τ t) (0,p.1,p.2),ho.preimage hc.continuous,
      hU ⟨h0 t ht,(hs t ht).2.2.1,mem_univ _⟩,hf.comp hc.contDiffOn (mapsTo_preimage _ _),?_⟩
    have hn : ∀ᶠ p in 𝓝[Slab.side I E] (t,x), p.1 ∈ Icc 0 (stop τ t) :=
      (continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun p hp => hp.1)).eventually
        (hs t ht).2.2.2
    filter_upwards [hn,self_mem_nhdsWithin] with p h1 h2
    exact backward_eq hZ (hs t ht).1 (hs _ h2.1).1 (hs t ht).2.1 (hs _ h2.1).2.1 h1
      (hs _ h2.1).2.2.1 _
  · have hd := ((hz t ht).solution 0 (h0 t ht) x).hasDerivWithinAt t (hs t ht).2.2.1
    have hd' : HasDerivWithinAt _ _ I t := hd.mono_of_mem_nhdsWithin (hs t ht).2.2.2
    refine hd'.congr_of_eventuallyEq ?_ rfl
    filter_upwards [(hs t ht).2.2.2,self_mem_nhdsWithin] with s h1 h2
    exact forward_eq hZ (hs s h2).1 (hs t ht).1 (hs s h2).2.1 (hs t ht).2.1 (hs s h2).2.2.1 h1 _
  · have hm := zero_mem hτ hI
    exact (hz 0 hm).initial 0 (h0 0 hm) x
  · exact (hz t ht).inverse (hs t ht).2.2.1 (h0 t ht) x
  · exact (hz t ht).inverse (h0 t ht) (hs t ht).2.2.1 x
  · exact ((hz t ht).unique 0 (h0 t ht) x w (solution_mono (hs t ht).1 (hs t ht).2.1 hd) hw
      (hs t ht).2.2.1).symm

end Glue

end Prefix

/-- Lemma `st:fd119-1:prefix-flow` for a bounded field on a closed or half-open prefix. -/
theorem prefix_flow [FiniteDimensional ℝ E] {τ K : ℝ} {I : Set ℝ} {Y : ℝ × E → E}
    (hτ : 0 < τ) (hI : I = Icc 0 τ ∨ I = Ico 0 τ) (hY : Slab.Smooth I Y) (hK : 0 ≤ K)
    (hb : ∀ t ∈ I, ∀ x, ‖Y (t,x)‖ ≤ K) : ∃ F G : ℝ × E → E, PrefixFlow I Y F G := by
  have hZ : ∀ r, 0 < r → Icc 0 r ⊆ I → ∃ Z, BoundedFlow 0 r K Y Z := fun r hr hJ =>
    bounded_flow hr (Prefix.restrict_smooth hY hJ) hK fun t ht x => hb t (hJ ht) x
  choose! Z hZ using hZ
  exact ⟨_,_,Prefix.glue hτ hI hZ⟩

end Curvature.Optical
