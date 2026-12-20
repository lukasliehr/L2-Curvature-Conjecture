import Curvature.Sobolev.LocalSmoothness.Cutoff
import Curvature.Sobolev.RealEmbedding
import Curvature.Analysis.Partition

/-!
# Smoothness from local integer Sobolev regularity

Corollary 4.38 (`st:fourier:local-smoothness`, part01.tex lines 6393–6492).
All derivative orders share one representative. Uniqueness is on the
given open set, including when it is empty. The proof for complex
targets uses their underlying finite-dimensional real Hilbert space.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] {Ω : Opens (Domain d)}
    {f : Domain d → E}

/-- A smooth representative as a function on the domain. The ambient
extension in this definition is unrestricted away from that domain. -/
def IsSmoothRepresentative [NormedSpace ℝ E] (Ω : Opens (Domain d)) (f : Domain d → E)
    (u : Ω → E) : Prop :=
  ∃ g : Domain d → E, ContDiffOn ℝ ∞ g Ω ∧ g =ᵐ[volume.restrict Ω] f ∧ ∀ x : Ω, u x = g x

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem global_representative {g : Domain d → E} (hg : MemLp g 2 volume)
    (hd : ∀ m : ℕ, HasL2Partials m (hg.toLp _)) :
    ∃ u : Domain d → E, ContDiff ℝ ∞ u ∧ u =ᵐ[volume] g := by
  have h (k : ℕ) : ∃ v : Domain d → E, ContDiff ℝ k v ∧ v =ᵐ[volume] g := by
    let m := k + d + 1
    have hs : (k : ℝ) + (d : ℝ) / 2 < (m : ℝ) := by
      unfold m
      push_cast
      linarith [(Nat.cast_nonneg (α := ℝ) d)]
    obtain ⟨w, hw⟩ := (Hs.mem_real_integer_iff m _).mpr (hd m)
    have ha := Hs.realRepresentative_ae ((le_add_of_nonneg_left (Nat.cast_nonneg k)).trans_lt hs)
      w (Nat.cast_nonneg m)
    rw [hw] at ha
    exact ⟨_, Hs.realRepresentative_contDiff hs w, ha.trans hg.coeFn_toLp⟩
  obtain ⟨u, hu, he⟩ := h 0
  refine ⟨u, contDiff_infty.mpr fun k => ?_, he⟩
  obtain ⟨v, hv, he'⟩ := h k
  exact (Measure.eq_of_ae_eq (he.trans he'.symm) hu.continuous hv.continuous).symm ▸ hv

private theorem local_representative (hf : LocalSquare Ω f) (hd : AllLocalPartials Ω f)
    (x : Ω) : ∃ (U : Set (Domain d)) (u : Domain d → E), IsOpen U ∧ x.val ∈ U ∧
      U ⊆ (Ω : Set (Domain d)) ∧ ContDiff ℝ ∞ u ∧ u =ᵐ[volume.restrict U] f := by
  obtain ⟨η, hη, _, hk, hs, ⟨W, ho, hw, he⟩, _⟩ :=
    euclidean_cutoff (isCompact_singleton (x := x.val)) Ω.isOpen (singleton_subset_iff.mpr x.property)
  obtain ⟨u, hu, hu'⟩ := global_representative (hf.cutoff hη hk hs) (hd.cutoff_L2 hf hη hk hs)
  refine ⟨W ∩ Ω, u, ho.inter Ω.isOpen, ⟨hw (mem_singleton x.val), x.property⟩,
    inter_subset_right, hu, ?_⟩
  filter_upwards [ae_restrict_of_ae hu', ae_restrict_mem (ho.inter Ω.isOpen).measurableSet]
    with y hy hy'
  rw [hy, he _ hy'.1, one_smul]

theorem local_smoothness_total (hf : LocalSquare Ω f) (hd : AllLocalPartials Ω f) :
    ∃ u : Domain d → E, ContDiffOn ℝ ∞ u Ω ∧ u =ᵐ[volume.restrict Ω] f ∧
      ∀ v : Domain d → E, ContDiffOn ℝ ∞ v Ω → v =ᵐ[volume.restrict Ω] f →
        EqOn v u Ω := by
  classical
  choose U v ho hx hs hv he using local_representative hf hd
  let u (x : Domain d) := if h : x ∈ Ω then v ⟨x,h⟩ x else 0
  have agree (a b : Ω) : EqOn (v a) (v b) (U a ∩ U b) := by
    have ha : v a =ᵐ[volume.restrict (U a ∩ U b)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (he a)
    have hb : v b =ᵐ[volume.restrict (U a ∩ U b)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (he b)
    exact Measure.eqOn_of_ae_eq (ha.trans hb.symm) (hv a).continuous.continuousOn
      (hv b).continuous.continuousOn (by rw [((ho a).inter (ho b)).interior_eq]; exact subset_closure)
  have heq (a : Ω) : EqOn u (v a) (U a) := by
    intro x h
    let b : Ω := ⟨x, hs a h⟩
    exact (dif_pos (hs a h)).trans (agree b a (show x ∈ U b ∩ U a from ⟨hx b,h⟩))
  have hu : ContDiffOn ℝ ∞ u Ω := by
    intro x h
    let a : Ω := ⟨x,h⟩
    exact ((hv a).contDiffAt.congr_of_eventuallyEq
      ((heq a).eventuallyEq_of_mem ((ho a).mem_nhds (hx a)))).contDiffWithinAt
  have ha : u =ᵐ[volume.restrict Ω] f := by
    obtain ⟨S, hS, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
    have hsub : (Ω : Set (Domain d)) ⊆ ⋃ a ∈ S, U a := by
      rw [hcover]
      exact fun x h => mem_iUnion.mpr ⟨⟨x,h⟩, hx ⟨x,h⟩⟩
    apply ae_restrict_of_ae_restrict_of_subset hsub
    rw [ae_restrict_biUnion_iff U hS]
    intro a _
    filter_upwards [ae_restrict_mem (ho a).measurableSet, he a] with y hy hy'
    exact (heq a hy).trans hy'
  exact ⟨u, hu, ha, fun _ hc he' => Measure.eqOn_of_ae_eq (he'.trans ha.symm)
    hc.continuousOn hu.continuousOn (by rw [Ω.isOpen.interior_eq]; exact subset_closure)⟩

theorem local_smoothness (hf : LocalSquare Ω f) (hd : AllLocalPartials Ω f) :
    ∃! u : Ω → E, IsSmoothRepresentative Ω f u := by
  obtain ⟨v, hv, he, hu⟩ := local_smoothness_total hf hd
  refine ⟨fun x => v x, ⟨v, hv, he, fun _ => rfl⟩, ?_⟩
  rintro u ⟨w, hw, ha, hh⟩
  exact funext fun x => (hh x).trans (hu w hw ha x.property)

end Real

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem local_smoothness_complex (hf : LocalSquare Ω f) (hd : AllLocalPartials Ω f) :
    ∃! u : Ω → E, IsSmoothRepresentative Ω f u := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact local_smoothness hf hd

end Complex
end Curvature.Sobolev
