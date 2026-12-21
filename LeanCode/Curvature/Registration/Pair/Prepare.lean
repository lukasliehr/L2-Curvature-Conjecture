import Curvature.Registration.Pair.Choices

/-!
# Two simultaneous registrations through the same time

For `st:fd217-1:registration`, shrink the available time once for the
compact cap and once for the exterior graph estimates. The compact
case already gives both hits. At every remaining point the two graph
conclusions refer to a single translated vacuum model.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf)
open Scalar (Target)
open Einstein.Cap (Half)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace Half M] [ChartedSpace Half M']
    [IsManifold I ∞ M] [IsManifold I ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I M'}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I J' g' t' ι' F')
    {a b w A B τ : ℝ}


structure Prepared (d : Development D I J g t ι F) (a b w : ℝ) : Prop where
  positive : 0 < w
  width : w < b
  small : b ≤ 1
  time : b ≤ a
  interval : Icc 0 a ⊆ J.carrier
  lapse : ∀ p : M, t p ∈ Icc 0 a → Curvature.lapse I g t p ≤ 1
  deficit : Tendsto (d.lapseDeficit b) (cocompact D.M) (𝓝 0)
  lower : ∀ x : D.M, ∀ s ∈ Ioo (0:ℝ) w, 4*s < ∫ v in Icc (0:ℝ) b, d.product.rate x v

namespace Prepared
variable {d} (h : Prepared d a b w)
include h

theorem pos : 0 < b := h.positive.trans h.width
theorem segment : Icc 0 b ⊆ J.carrier := (Icc_subset_Icc_right h.time).trans h.interval
theorem upper (p : M) (hp : t p ∈ Icc 0 b) : Curvature.lapse I g t p ≤ 1 :=
  h.lapse p (Icc_subset_Icc_right h.time hp)

theorem graphs (hd : d.Smooth) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (ht : b ≤ SmallGraph.delta τ (1/100) A B)
    (hg : ∀ p, t p ∈ Icc 0 a →
      Real.sqrt (g p (d.normalAcceleration p) (d.normalAcceleration p)) ≤ A)
    {x : D.M} {G : Target → Chart.Form Target} {χ : OpenPartialHomeomorph D.M X}
    (hm : EndModel.Match D x τ B G χ) :
    prefixGraphs d h.pos h.segment G τ χ :=
  d.reversed_prefix_graphs hd h.pos h.segment hA hB ht h.upper
    (fun p hp => hg p (Icc_subset_Icc_right h.time hp)) hm

end Prepared

def Alternative (h : Prepared d a b w) (h' : Prepared d' a b w) (x : D.M) : Prop :=
  (∀ s ∈ Ioo (0:ℝ) w, Hit I I g g' t t' ι ι' F F' a b s x) ∨
    ∃ (τ : ℝ) (G : Target → Chart.Form Target) (χ : OpenPartialHomeomorph D.M X),
      Model G τ ∧ prefixGraphs d h.pos h.segment G τ χ ∧
        prefixGraphs d' h'.pos h'.segment G τ χ ∧ x ∈ χ.source ∧ χ x = 0

theorem prepare (hd : d.Smooth) (had : d.Admissible) (hd' : d'.Smooth) (had' : d'.Admissible)
    (ha : 0 < a) (hj : Icc 0 a ⊆ J.carrier) (hj' : Icc 0 a ⊆ J'.carrier)
    (hP : D.P 1 < ⊤) :
    ∃ b w : ℝ, ∃ (h : Prepared d a b w) (h' : Prepared d' a b w),
      ∀ x, Alternative d d' h h' x ∧ Alternative d' d h' h x := by
  obtain ⟨K,τ,B,hK,hτ,hB,hext⟩ := exterior_models D had.initial_end hP
  obtain ⟨A,hA,hu,hg⟩ := initial_bounds d hd had ha hj
  obtain ⟨A',_,hu',hg'⟩ := initial_bounds d' hd' had' ha hj'
  obtain ⟨e,he,hι⟩ := core_match d d' hd hd' ha hK
  obtain ⟨c,hc,hcore⟩ := core_width d d' he hK hι
  let δ := SmallGraph.delta τ (1/100) (max A A') B
  have hm := hA.trans (le_max_left A A')
  have hδ : 0 < δ := SmallGraph.delta_pos hτ (by norm_num) hm hB
  let b := min (min a 1) (min (c/2) δ)
  have hb : 0 < b := by unfold b; positivity
  have hba : b ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hb₁ : b ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hbδ : b ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hbc : b < c := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hc))
  have hi : Icc 0 b ⊆ Icc 0 a := Icc_subset_Icc_right hba
  have hp := hi.trans hj
  have hp' := hi.trans hj'
  obtain ⟨ht,ht',w,hw,hl⟩ := common_width d d' hb hp hp'
    (fun z hz => hu z (hi hz)) (fun z hz => hu' z (hi hz))
  have h : Prepared d a b w := ⟨hw.1,hw.2,hb₁,hba,hj,hu,ht,fun x s hs => (hl x s hs).1⟩
  have h' : Prepared d' a b w := ⟨hw.1,hw.2,hb₁,hba,hj',hu',ht',fun x s hs => (hl x s hs).2⟩
  refine ⟨b,w,h,h',fun x => ?_⟩
  by_cases hx : x ∈ K
  · have H (s : ℝ) (hs : s ∈ Ioo 0 w) :=
      hcore b hb hbc hp hp' hu hu' x hx s hs.1
        ((by linarith [hs.1] : s < 4*s).trans (hl x s hs).1)
        ((by linarith [hs.1] : s < 4*s).trans (hl x s hs).2)
    exact ⟨Or.inl fun s hs => (H s hs).1,Or.inl fun s hs => (H s hs).2⟩
  obtain ⟨G,χ,hG⟩ := hext x hx
  have h₁ := h.graphs hd hm hB hbδ (fun p ht => (hg p ht).trans (le_max_left _ _)) hG
  have h₂ := h'.graphs hd' hm hB hbδ (fun p ht => (hg' p ht).trans (le_max_right _ _)) hG
  exact ⟨Or.inr ⟨τ,G,χ,hG.model,h₁,h₂,hG.centre,hG.zero⟩,
    Or.inr ⟨τ,G,χ,hG.model,h₂,h₁,hG.centre,hG.zero⟩⟩

end Curvature.Registration.WaveHit
