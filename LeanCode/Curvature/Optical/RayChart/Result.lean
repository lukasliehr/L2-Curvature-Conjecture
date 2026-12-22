import Curvature.Optical.RayChart.Extension

/-!
# Quantitative angular charts from ray bounds

Theorem `st:active-optical:ray-chart:quantitative`. The increment `c_*` depends on the numerical
bounds only. The test on the rays is assumed either over I or over all shorter prefixes. The
extended phases satisfy the same test on the closed prefix, so all conclusions hold with the
same constants on I for the given phases and on `[0,τ]` for the extended ones.
-/

open Filter MeasureTheory Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical

open Angular (Sphere Space)
open NormalizedPhase (Product SignedPhase Conclusions RayTest InitialTest scaled)
open NormalData (Event Family Sign slice Window)

namespace NormalData

variable {B : NormalBounds} {D : NormalData B} {τ η : ℝ} {I : Set ℝ}

/-- The lapse range persists at the end of a half-open prefix. -/
theorem lapse_closed (hτ : 0 < τ) (hL : τ ≤ B.L) (hI : I = Icc 0 τ ∨ I = Ico 0 τ)
    (hn : ∀ t ∈ I, ∀ x, D.n (t,x) ∈ Icc (1/2 : ℝ) 2) :
    ∀ t ∈ Icc 0 τ, ∀ x, D.n (t,x) ∈ Icc (1/2 : ℝ) 2 := fun t ht x => by
  have hc : closure I = Icc 0 τ := by
    obtain rfl | rfl := hI
    exacts [isClosed_Icc.closure_eq,closure_Ico hτ.ne]
  have hs : ContinuousOn (fun s => D.n (s,x)) (closure I) := by
    rw [hc]
    exact D.smooth_n.smooth.continuousOn.comp (by fun_prop) fun s hs =>
      ⟨Icc_subset_Icc_right hL hs,mem_univ _⟩
  have hm := MapsTo.closure_of_continuousOn (f := fun s => D.n (s,x)) (s := I)
    (t := Icc (1/2 : ℝ) 2) (fun s hs => hn s hs x) hs
  rw [isClosed_Icc.closure_eq] at hm
  exact hm (hc.symm ▸ ht)

/-- The product over the closed prefix contains the one over I as a relatively open part. -/
theorem product_extends (hS : B.L ≤ 1) (hτ : 0 < τ) (hL : τ ≤ B.L)
    (hI : I = Icc 0 τ ∨ I = Ico 0 τ) (hn : ∀ t ∈ I, ∀ x, D.n (t,x) ∈ Icc (1/2 : ℝ) 2)
    (hn' : ∀ t ∈ Icc 0 τ, ∀ x, D.n (t,x) ∈ Icc (1/2 : ℝ) 2) :
    (D.product hS hτ hL hI hn).Extends (D.product hS hτ hL (.inl rfl) hn') := by
  refine ⟨?_,fun t ht => ?_,rfl,rfl⟩ <;> obtain rfl | rfl := hI
  · exact Subset.rfl
  · exact Ico_subset_Icc_self
  · rfl
  · have he : Ico 0 τ = Icc 0 τ ∩ Iio τ := by
      ext s
      exact ⟨fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [he]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))

end NormalData

/-- Theorem `st:active-optical:ray-chart:quantitative`. The hypotheses are the signed equations with
their seeds on I and the two tests on one branch. The conclusions on a product are listed in
`NormalizedPhase.Conclusions` and `NormalizedPhase.Charts`. -/
theorem quantitative_charts (B : NormalBounds) (hS : B.L ≤ 1) : ∃ c : ℝ, 0 < c ∧
    ∀ (D : NormalData B) {τ : ℝ} {I : Set ℝ} (hτ : 0 < τ) (hL : τ ≤ B.L)
      (hI : I = Icc 0 τ ∨ I = Ico 0 τ) (hn : ∀ t ∈ I, ∀ x, D.n (t,x) ∈ Icc (1/2 : ℝ) 2)
      (u : Sign → Family), (∀ σ, SignedPhase (D.product hS hτ hL hI hn) D.a σ (u σ)) →
      ∀ (σ₀ : Sign) (η : ℝ), η ∈ Icc (0:ℝ) (1/1000) →
      (RayTest (D.product hS hτ hL hI hn) (scaled σ₀ (u σ₀)) I η ∨
        ∀ r, 0 < r → r < τ →
          RayTest (D.product hS hτ hL hI hn) (scaled σ₀ (u σ₀)) (Icc 0 r) η) →
      InitialTest (D.product hS hτ hL hI hn) (scaled σ₀ (u σ₀)) η →
      Conclusions (D.product hS hτ hL hI hn) D.a η u ∧
      ∃ v : Sign → Family,
        (∀ σ, D.Phase σ (Icc 0 (τ + min ((B.L - τ)/2) c)) (v σ) ∧
          (∀ t ∈ Icc 0 (τ + min ((B.L - τ)/2) c), ∀ x w, Dx (slice (v σ) t) w x ≠ 0) ∧
          ∀ t ∈ I, ∀ x w, v σ (t,x,w) = u σ (t,x,w)) ∧
        ∃ hn' : ∀ t ∈ Icc 0 τ, ∀ x, D.n (t,x) ∈ Icc (1/2 : ℝ) 2,
          (∀ σ, SignedPhase (D.product hS hτ hL (.inl rfl) hn') D.a σ (v σ)) ∧
          Conclusions (D.product hS hτ hL (.inl rfl) hn') D.a η v := by
  refine ⟨B.increment 2,B.increment_pos one_le_two,?_⟩
  intro D τ I hτ hL hI hn u hu σ₀ η hη hr hi
  let P := D.product hS hτ hL hI hn
  have hw : Window B.L I := ⟨τ,hτ,hL,hI⟩
  have hsub : ∀ r < τ, Icc 0 r ⊆ I := fun r hl s hs => by
    obtain rfl | rfl := hI
    exacts [⟨hs.1,hs.2.trans hl.le⟩,⟨hs.1,hs.2.trans_lt hl⟩]
  have hr' : ∀ r, 0 < r → r < τ → RayTest P (scaled σ₀ (u σ₀)) (Icc 0 r) η := by
    rcases hr with h | h
    · exact fun r _ hr => h.mono (hsub r hr)
    · exact h
  have hC := NormalizedPhase.conclusions D.smooth_a D.charts hu B.ordered
    (fun t ht x v => (D.metric t (hw.subset ht) x v).2) hη (RayTest.of_prefixes hr') hi
  refine ⟨hC,?_⟩
  have hδ : min ((B.L - τ)/2) (B.increment 2) ∈ Icc 0 (B.increment 2) :=
    ⟨le_min (by linarith) (B.increment_pos one_le_two).le,min_le_right _ _⟩
  have hL' : τ + min ((B.L - τ)/2) (B.increment 2) ≤ B.L := by
    linarith [min_le_left ((B.L - τ)/2) (B.increment 2)]
  have hio : Ico 0 τ ⊆ I := fun s hs => hsub s hs.2 ⟨hs.1,le_rfl⟩
  have hiC : I ⊆ Icc 0 (τ + min ((B.L - τ)/2) (B.increment 2)) := fun s hs => by
    have : s ∈ Icc 0 τ := by
      obtain rfl | rfl := hI
      exacts [hs,⟨hs.1,hs.2.le⟩]
    exact ⟨this.1,this.2.trans (le_add_of_nonneg_right hδ.1)⟩
  have hext (σ : Sign) := by
    have hp := ((NormalData.signed_iff (P := P) rfl rfl hw).mp (hu σ)).1
    have hc := NormalData.comparison_of_charts (P := P) rfl hη (hC.charts σ)
    exact hp.continuation hτ hio ⟨hc.1,fun t ht => hc.2 t (hio ht)⟩ hδ hL'
  choose v hv hD hvu using hext
  have hag (σ : Sign) (t : ℝ) (ht : t ∈ I) (x : Space) (w : Sphere) : v σ (t,x,w) = u σ (t,x,w) :=
    hvu σ t ⟨ht,hiC ht⟩ x w
  refine ⟨v,fun σ => ⟨hv σ,hD σ,hag σ⟩,NormalData.lapse_closed hτ hL hI hn,?_⟩
  let P' := D.product hS hτ hL (.inl rfl) (NormalData.lapse_closed hτ hL hI hn)
  have hcl : Icc 0 τ ⊆ Icc 0 (τ + min ((B.L - τ)/2) (B.increment 2)) :=
    Icc_subset_Icc_right (le_add_of_nonneg_right hδ.1)
  have hw' : Window B.L (Icc 0 τ) := ⟨τ,hτ,hL,.inl rfl⟩
  have hv' (σ : Sign) : SignedPhase P' D.a σ (v σ) :=
    (NormalData.signed_iff (P := P') rfl rfl hw').mpr
      ⟨(hv σ).restrict hcl hw',fun t ht => hD σ t (hcl ht)⟩
  have hE := NormalData.product_extends hS hτ hL hI hn (NormalData.lapse_closed hτ hL hI hn)
  have hU (θ : Sphere) (q : Event) (hq : q ∈ P.slab) :
      scaled σ₀ (u σ₀) (q.1,q.2,θ) = scaled σ₀ (v σ₀) (q.1,q.2,θ) :=
    congrArg (fun r => σ₀.val * r) (hag σ₀ q.1 hq.1 q.2 θ).symm
  have ht : ∀ r, 0 < r → r < τ → RayTest P' (scaled σ₀ (v σ₀)) (Icc 0 r) η := fun r h0 h1 =>
    (hr' r h0 h1).transfer hE (hu σ₀).normalized (s := id) hU (hsub r h1) measurableSet_Icc
  exact ⟨hv',NormalizedPhase.conclusions D.smooth_a D.charts hv' B.ordered
    (fun t ht x v => (D.metric t (hw'.subset ht) x v).2) hη (RayTest.of_prefixes ht)
    (hi.extend hE hw.start hU)⟩

end Curvature.Optical
