import Curvature.ScalarRegion.CutData

/-!
# Relative germs of the scalar currents

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). The whole slab
determines each derivative even when the flux is evaluated on a
singleton time cut. No global continuation of the scalar is needed.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

abbrev Germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set ChartPoint) (p : ChartPoint) (f : ChartPoint → F) :=
  Coarea.ExtendsAt ∞ S p f

namespace Germ

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set ChartPoint} {p : ChartPoint}
    {f g : ChartPoint → F}

theorem restrict {K : Set ChartPoint} (h : Germ S p f) (hs : K ⊆ S) : Germ K p f := by
  obtain ⟨a,U,ho,hp,ha,he⟩ := h
  exact ⟨a,U,ho,hp,ha,he.mono (inter_subset_inter hs Subset.rfl)⟩

theorem continuous {K : Set ChartPoint} (hs : K ⊆ S)
    (h : ∀ p ∈ K, Germ S p f) : ContinuousOn f K :=
  ChartSmooth.smoothOn (show ChartSmooth K f from
    fun _ hp => restrict (h _ hp) hs) |>.continuousOn

theorem const (a : F) : Germ S p (fun _ => a) :=
  ⟨_,univ,isOpen_univ,mem_univ _,contDiffOn_const,eqOn_refl _ _⟩

theorem add (h : Germ S p f) (k : Germ S p g) : Germ S p (fun q => f q + g q) := by
  obtain ⟨a,U,hu,hp,ha,he⟩ := h
  obtain ⟨b,V,hv,hq,hb,hf⟩ := k
  exact ⟨_,U ∩ V,hu.inter hv,⟨hp,hq⟩,
    (ha.mono inter_subset_left).add (hb.mono inter_subset_right),
    fun _ hx => congrArg₂ (· + ·) (he ⟨hx.1,hx.2.1⟩) (hf ⟨hx.1,hx.2.2⟩)⟩

theorem sub (h : Germ S p f) (k : Germ S p g) : Germ S p (fun q => f q - g q) := by
  obtain ⟨a,U,hu,hp,ha,he⟩ := h
  obtain ⟨b,V,hv,hq,hb,hf⟩ := k
  exact ⟨_,U ∩ V,hu.inter hv,⟨hp,hq⟩,
    (ha.mono inter_subset_left).sub (hb.mono inter_subset_right),
    fun _ hx => congrArg₂ (· - ·) (he ⟨hx.1,hx.2.1⟩) (hf ⟨hx.1,hx.2.2⟩)⟩

theorem neg (h : Germ S p f) : Germ S p (fun q => -f q) := by
  obtain ⟨a,U,hu,hp,ha,he⟩ := h
  exact ⟨_,U,hu,hp,ha.neg,fun _ hx => congrArg Neg.neg (he hx)⟩

theorem smul {w : ChartPoint → ℝ} (h : Germ S p w) (k : Germ S p f) :
    Germ S p (fun q => w q • f q) := by
  obtain ⟨a,U,hu,hp,ha,he⟩ := h
  obtain ⟨b,V,hv,hq,hb,hf⟩ := k
  exact ⟨_,U ∩ V,hu.inter hv,⟨hp,hq⟩,
    (ha.mono inter_subset_left).smul (hb.mono inter_subset_right),
    fun _ hx => congrArg₂ (· • ·) (he ⟨hx.1,hx.2.1⟩) (hf ⟨hx.1,hx.2.2⟩)⟩

theorem apply {L : ChartPoint → F →L[ℝ] G} (h : Germ S p L) (k : Germ S p f) :
    Germ S p (fun q => L q (f q)) := by
  obtain ⟨a,U,hu,hp,ha,he⟩ := h
  obtain ⟨b,V,hv,hq,hb,hf⟩ := k
  refine ⟨fun q => a q (b q),U ∩ V,hu.inter hv,⟨hp,hq⟩,
    (ha.mono inter_subset_left).clm_apply (hb.mono inter_subset_right),?_⟩
  intro q hq
  dsimp only
  rw [he ⟨hq.1,hq.2.1⟩,hf ⟨hq.1,hq.2.2⟩]

theorem sum {K : Type*} [Fintype K] {F₀ : K → ChartPoint → F}
    (h : ∀ i, Germ S p (F₀ i)) : Germ S p (fun q => ∑ i, F₀ i q) := by
  classical
  suffices ∀ s : Finset K, Germ S p (fun q => ∑ i ∈ s, F₀ i q) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (S := S) (p := p) (0 : F))
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact add (h i) ih

theorem derivative (h : Germ S p f) (hs : UniqueDiffOn ℝ S) :
    Germ S p (fderivWithin ℝ f S) := by
  obtain ⟨a,U,hu,hp,ha,he⟩ := h
  exact ⟨fderiv ℝ a,U,hu,hp,ha.fderiv_of_isOpen hu (by simp),
    fun _ hx => (ChartSmooth.derivative_eq hs hu ha he hx.1 hx.2).symm⟩

end Germ
end Curvature.ScalarRegion
