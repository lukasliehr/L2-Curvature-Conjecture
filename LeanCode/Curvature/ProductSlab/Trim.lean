import Curvature.ProductSlab.Faces

/-!
# Trims of the labelled faces

The last part of Lemma `st:fd156-1:faces`. The trim of a label `(σ,ω,c,[r,r'])` by a window is
the label with the interval `[r,r'] ∩ [a,b]`, when this has positive length and the set is
nonempty. Its measure and its tangent derivatives are the restrictions. In all other cases the
face measure of the window vanishes, since single times are null.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab.Face

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Optical.ReferenceCut

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {V W : Window S} (H : Face D W)
    (h : V.J.carrier ⊆ W.J.carrier) {f : W.J × Space → ℝ}

/-- The trimmed label over a smaller window. -/
def trim (hr : max H.r V.a < min H.r' V.b)
    (hn : ∃ q : V.J × Space, D.w V H.σ H.θ q = H.c ∧ q.1.val ∈ Icc (max H.r V.a) (min H.r' V.b)) :
    Face D V where
  σ := H.σ
  θ := H.θ
  c := H.c
  r := max H.r V.a
  r' := min H.r' V.b
  lt := hr
  sub := Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  nonempty := hn

theorem trim_interval (s : ℝ) :
    s ∈ Icc (max H.r V.a) (min H.r' V.b) ↔ s ∈ Icc H.r H.r' ∧ s ∈ V.J.carrier :=
  ⟨fun hs => ⟨⟨(le_max_left _ _).trans hs.1,hs.2.trans (min_le_left _ _)⟩,
    ⟨(le_max_right _ _).trans hs.1,hs.2.trans (min_le_right _ _)⟩⟩,
    fun hs => ⟨max_le hs.1.1 hs.2.1,le_min hs.1.2 hs.2.2⟩⟩

section Trim

variable (hr : max H.r V.a < min H.r' V.b)
    (hn : ∃ q : V.J × Space, D.w V H.σ H.θ q = H.c ∧ q.1.val ∈ Icc (max H.r V.a) (min H.r' V.b))

/-- The trimmed face is the part of the face in the smaller window. -/
theorem trim_carrier : (H.trim hr hn).carrier = cut h ⁻¹' H.carrier := by
  ext q
  exact ⟨fun hq => ⟨hq.1,((H.trim_interval _).mp hq.2).1⟩,
    fun hq => ⟨hq.1,(H.trim_interval _).mpr ⟨hq.2,q.1.property⟩⟩⟩

/-- The measure of the trimmed label is the restricted measure of the face. -/
theorem trim_measure : (H.trim hr hn).measure.map (cut h) =
    H.measure.restrict {q | q.1.val ∈ V.J.carrier} := by
  have hI : MeasurableSet {q : W.J × Space | q.1.val ∈ Icc (max H.r V.a) (min H.r' V.b)} :=
    time_measurable W.J measurableSet_Icc
  have hV := time_measurable W.J V.J.connected.measurableSet
  have he : {q : V.J × Space | q.1.val ∈ Icc (max H.r V.a) (min H.r' V.b)} =
      cut h ⁻¹' {q | q.1.val ∈ Icc (max H.r V.a) (min H.r' V.b)} := rfl
  have hm := (cut_measurableEmbedding h).measurable
  refine ((congrArg (fun s => ((D.level V H.σ H.θ H.c).restrict s).map (cut h)) he).trans
    (Measure.restrict_map hm hI).symm).trans ?_
  rw [D.level_cut h,H.measure_eq,Measure.restrict_restrict hI,Measure.restrict_restrict hV]
  refine congrArg _ (Set.ext fun q => ?_)
  constructor
  · exact fun hq => ⟨hq.2,((H.trim_interval _).mp hq.1).1⟩
  · exact fun hq => ⟨(H.trim_interval _).mpr ⟨hq.2,hq.1⟩,hq.1⟩

/-- The section gradient of the trimmed label restricts. -/
theorem trim_screen (hf : SmoothScalar A f) (q : V.J × Space) :
    (H.trim hr hn).screen (f ∘ cut h) q = H.screen f (cut h q) := D.screen_cut h H.σ H.θ hf q

/-- The generator of the trimmed label restricts. -/
theorem trim_generator (q : V.J × Space) :
    mfderiv A A (cut h) q ((H.trim hr hn).L q) = H.L (cut h q) := D.generator_cut h H.σ H.θ q

/-- The derivative along the generator of the trimmed label restricts. -/
theorem trim_ray (hf : MDifferentiable A 𝓘(ℝ,ℝ) f) (q : V.J × Space) :
    (H.trim hr hn).ray (f ∘ cut h) q = H.ray f (cut h q) := D.ray_cut h H.σ H.θ hf q

/-- Face norms of the trimmed label are the norms on the part of the face in the window. -/
theorem trim_norm {E : Type*} [TopologicalSpace E] [ContinuousENorm E] (p : ℝ≥0∞)
    (F : W.J × Space → E) : (H.trim hr hn).norm p (F ∘ cut h) =
      eLpNorm F p (H.measure.restrict {q | q.1.val ∈ V.J.carrier}) := by
  rw [← H.trim_measure h hr hn]
  exact ((cut_measurableEmbedding h).eLpNorm_map_measure).symm

theorem trim_norm_le {E : Type*} [TopologicalSpace E] [ContinuousENorm E] (p : ℝ≥0∞)
    (F : W.J × Space → E) : (H.trim hr hn).norm p (F ∘ cut h) ≤ H.norm p F := by
  rw [H.trim_norm h hr hn]
  exact eLpNorm_mono_measure F Measure.restrict_le_self

end Trim

/-- Empty trims contribute zero to face integrals. -/
theorem trim_empty (he : ∀ q : W.J × Space, q ∈ H.carrier → q.1.val ∉ V.J.carrier) :
    H.measure.restrict {q | q.1.val ∈ V.J.carrier} = 0 := by
  rw [Measure.restrict_eq_zero]
  refine measure_mono_null (t := (H.carrier)ᶜ) (fun q hq hc => he q hc hq) ?_
  exact mem_ae_iff.mp H.measure_mem

/-- A trim to a single time contributes zero to face integrals. -/
theorem trim_single (hr : ¬ max H.r V.a < min H.r' V.b) :
    H.measure.restrict {q | q.1.val ∈ V.J.carrier} = 0 := by
  rw [Measure.restrict_eq_zero]
  have hs : {q : W.J × Space | q.1.val ∈ V.J.carrier} ⊆
      {q | q.1.val = max H.r V.a} ∪ (H.carrier)ᶜ := by
    intro q hq
    by_cases hc : q ∈ H.carrier
    · have h' := (H.trim_interval q.1.val).mpr ⟨hc.2,hq⟩
      exact Or.inl (le_antisymm (h'.2.trans (not_lt.mp hr)) h'.1)
    · exact Or.inr hc
  exact measure_mono_null hs (measure_union_null (H.measure_time _) (mem_ae_iff.mp H.measure_mem))

/-- Every face over a window either has zero measure in a smaller window, or its trim is a label
over the smaller window with the restricted measure and the restricted tangent derivatives. -/
theorem trim_cases : H.measure.restrict {q | q.1.val ∈ V.J.carrier} = 0 ∨
    ∃ H' : Face D V, H'.σ = H.σ ∧ H'.θ = H.θ ∧ H'.c = H.c ∧
      H'.r = max H.r V.a ∧ H'.r' = min H.r' V.b ∧
      H'.measure.map (cut h) = H.measure.restrict {q | q.1.val ∈ V.J.carrier} ∧
      ∀ f, SmoothScalar A f → ∀ q, H'.screen (f ∘ cut h) q = H.screen f (cut h q) ∧
        H'.ray (f ∘ cut h) q = H.ray f (cut h q) := by
  by_cases hr : max H.r V.a < min H.r' V.b
  · by_cases hn : ∃ q : V.J × Space, D.w V H.σ H.θ q = H.c ∧
        q.1.val ∈ Icc (max H.r V.a) (min H.r' V.b)
    · exact Or.inr ⟨H.trim hr hn,rfl,rfl,rfl,rfl,rfl,H.trim_measure h hr hn,fun f hf q =>
        ⟨H.trim_screen h hr hn hf q,H.trim_ray h hr hn hf.mdifferentiable q⟩⟩
    · refine Or.inl (H.trim_empty fun q hq hV => hn ⟨(⟨q.1.val,hV⟩,q.2),hq.1,?_⟩)
      exact (H.trim_interval _).mpr ⟨hq.2,hV⟩
  · exact Or.inl (H.trim_single hr)

/-- A label over a smaller window is a label over the larger window. -/
def extend (H : Face D V) (h : V.J.carrier ⊆ W.J.carrier) : Face D W where
  σ := H.σ
  θ := H.θ
  c := H.c
  r := H.r
  r' := H.r'
  lt := H.lt
  sub := H.sub.trans h
  nonempty := by
    obtain ⟨q,hq⟩ := H.nonempty
    exact ⟨cut h q,hq⟩

section Extend

variable (K : Face D V)

theorem extend_measure : (K.extend h).measure = K.measure.map (cut h) := by
  have hI : MeasurableSet {q : W.J × Space | q.1.val ∈ Icc K.r K.r'} :=
    time_measurable W.J measurableSet_Icc
  refine Eq.trans ?_ (Measure.restrict_map (cut_measurableEmbedding h).measurable hI)
  rw [show (K.extend h).measure = (D.level W K.σ K.θ K.c).restrict {q | q.1.val ∈ Icc K.r K.r'}
    from rfl]
  refine Eq.trans ?_ (congrArg (fun μ => Measure.restrict μ _) (D.level_cut h K.σ K.θ K.c)).symm
  rw [Measure.restrict_restrict hI]
  exact congrArg _ (Set.ext fun q => ⟨fun hq => ⟨hq,K.sub hq⟩,fun hq => hq.1⟩)

theorem extend_norm {E : Type*} [TopologicalSpace E] [ContinuousENorm E] (p : ℝ≥0∞)
    (F : W.J × Space → E) : (K.extend h).norm p F = K.norm p (F ∘ cut h) := by
  rw [norm,K.extend_measure h]
  exact (cut_measurableEmbedding h).eLpNorm_map_measure

theorem extend_screen (hf : SmoothScalar A f) (q : V.J × Space) :
    K.screen (f ∘ cut h) q = (K.extend h).screen f (cut h q) := D.screen_cut h K.σ K.θ hf q

theorem extend_ray (hf : MDifferentiable A 𝓘(ℝ,ℝ) f) (q : V.J × Space) :
    K.ray (f ∘ cut h) q = (K.extend h).ray f (cut h q) := D.ray_cut h K.σ K.θ hf q

end Extend
end Curvature.ProductSlab.Face
