import Curvature.Coulomb.Exhaustion
import Curvature.Introduction.Development.AtlasCut
import Curvature.Terminal.BufferWindow.Slices
import Curvature.Terminal.Entry.Crossing
import Curvature.Terminal.WindowBounds.Result
import Curvature.Terminal.WindowBounds.Ricci

/-!
# One coefficient estimate at the initial and later cuts

Lemma `st:a20-reference-buffer:coefficients`. The coefficient data for crossing on
`[0,(b+c)/2]` give continuous paths of the metric and of the Ricci norm. A comparison and a Ricci
bound at the times before b therefore hold, with twice the constants, on `[0,b+r]` for some positive
r. The slice constants depend on the comparison constant only.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.Entry

open Bel (ChartSmooth)
open Coulomb (IsExhausted IsRicci IsSobolev)
open Harmonic (X)
open LowReference (CrossingCoefficients chart_fields window)
open MetricWeights (Comparable)
open Restart.GraphSlab (lengthSup)
open Sobolev (classicalGradient)
open Temporal (Leaf)

local notation "S₃" => 𝓘(ℝ,X)

universe u

/-! ### Comparison constants -/

theorem comparable_mono {g : BilinearField 𝓘(ℝ,X) X} {l l' : ℝ} (hl : 0 < l) (h : l ≤ l')
    (hg : Comparable g l) : Comparable g l' := fun x v =>
  ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hl h) (sq_nonneg _)).trans (hg x v).1,
    (hg x v).2.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

/-- A metric whose components differ by at most `(2l)⁻¹` from those of an l-comparable metric is
comparable with the constant `2l`. -/
theorem comparable_near {g g' : BilinearField 𝓘(ℝ,X) X} {l : ℝ} (hl : 1 ≤ l) (hg : Comparable g l)
    (h : ∀ x, ‖components g' x - components g x‖ ≤ (2*l)⁻¹) : Comparable g' (2*l) := by
  intro x v
  have h₁ := Harmonic.Flatten.quadratic_error (h x) v
  rw [Recovery.LapseStep.components_quadratic,Recovery.LapseStep.components_quadratic] at h₁
  obtain ⟨h₂,h₃⟩ := abs_le.mp h₁
  obtain ⟨h₄,h₅⟩ := hg x v
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hi : (2*l)⁻¹ ≤ l := (inv_le_one_of_one_le₀ (by linarith)).trans hl
  have he : l⁻¹ = (2*l)⁻¹ + (2*l)⁻¹ := by
    field_simp
    norm_num
  have hv := sq_nonneg ‖v‖
  constructor
  · rw [he,add_mul] at h₄
    linarith
  · have := mul_le_mul_of_nonneg_right hi hv
    linarith

/-- The pullback of a pullback under the inverse diffeomorphism. -/
theorem induced_symm {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M]
    [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ M] [IsManifold 𝓘(ℝ,X) ∞ N]
    (e : M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ N) (g : BilinearField 𝓘(ℝ,X) N) :
    inducedField S₃ S₃ e.symm (inducedField S₃ S₃ e g) = g := by
  rw [IsometricPullback.induced_comp e.symm.contMDiff e.contMDiff,
    show (e ∘ e.symm : N → N) = id from funext e.apply_symm_apply]
  funext p
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [inducedField_apply,mfderiv_id]
  rfl

/-- The Ricci norm does not depend on the way in which the Borel structure is given. -/
theorem ricci_borel {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    [SecondCountableTopology N] {g : BilinearField 𝓘(ℝ,X) N} (hg : IsRiemannian 𝓘(ℝ,X) g)
    {m m' : MeasurableSpace N} (hm : @BorelSpace N _ m) (hm' : @BorelSpace N _ m') :
    @Harmonic.ricciSize N _ _ _ g hg m hm _ univ =
      @Harmonic.ricciSize N _ _ _ g hg m' hm' _ univ := by
  obtain rfl : m = m' := hm.measurable_eq.trans hm'.measurable_eq.symm
  rfl

/-- The common exhaustion constant for the comparison constant Λ, from the fixed unit cutoff. -/
def exhaustionConstant (Λ : ℝ) : ℝ :=
  max 1 (max (Λ ^ (1/2:ℝ) * (eLpNorm (classicalGradient Weighted.θ) ⊤ volume).toReal)
    (Λ * (eLpNorm (classicalGradient Weighted.θ) 3 volume).toReal))

section Development

variable {D : MaximalData.{u}} {Λ₀ : ℝ} (C : InitialCoordinates D Λ₀) {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    (d : Development D I J h t ι F)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The slice hypotheses (S) and (E) on a leaf from the comparison of its Cartesian metric. -/
theorem leaf_slices (s : J) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hc : Comparable (LowReference.chartMetric d C.x s.val) Λ) :
    IsSobolev (d.datum s).metric (4/√3 * Λ^(3/2:ℝ)) ∧
      IsExhausted (d.datum s).metric (exhaustionConstant Λ) := by
  have he : inducedField S₃ S₃ (C.leafMap d s).symm (LowReference.chartMetric d C.x s.val) =
      (d.datum s).g := by
    rw [(chart_fields d C.x s).1]
    exact induced_symm (C.leafMap d s) _
  have hh : IsRiemannian S₃ (LowReference.chartMetric d C.x s.val) :=
    Harmonic.SmallCarrier.riemannian C.x.symm (d.product.riemannian d.space s)
  obtain ⟨h₁,h₂,h₃,-,h₄,-⟩ := Weighted.unit_cutoff
  obtain ⟨-,h₅,-,-,h₆⟩ := Coulomb.exhaustion hh hΛ hc h₁ h₂ h₃
    fun x hx => h₄ x (mem_ball_zero_iff.mp hx).le
  let e : (d.datum s).M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X := (C.leafMap d s).symm
  exact ⟨BufferWindow.sobolev_pull e (d.datum s).metric hh he h₅,
    BufferWindow.exhausted_pull e (d.datum s).metric hh he (h₆ _ le_rfl)⟩

/-- The essential supremum of the second form on a leaf is the supremum of its length. -/
theorem leaf_sup (s : J) :
    eLpNorm (d.secondLength s) ⊤ (d.volume s) = lengthSup (d.datum s) := by
  rw [d.sup_eq s (d.lengths_continuous s).2.1]
  exact iSup_congr fun p => Real.enorm_of_nonneg (Real.sqrt_nonneg _)

/-- The two paths of the record near a time b of the interval: within a positive distance the metric
components and the Ricci norms differ from those at b by less than ε. -/
theorem paths_near {a Λ ν b ε : ℝ} (H : CrossingCoefficients d C.x 0 a Λ ν) (hb : b ∈ Icc 0 a)
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 a, |s - b| < δ →
      (∀ x, ‖components (LowReference.chartMetric d C.x s) x -
        components (LowReference.chartMetric d C.x b) x‖ ≤ ε) ∧
      ∀ (hs : s ∈ J.carrier) (hb' : b ∈ J.carrier),
        Harmonic.ricciSize (d.datum ⟨s,hs⟩).metric univ < ⊤ ∧
          |(Harmonic.ricciSize (d.datum ⟨s,hs⟩).metric univ).toReal -
            (Harmonic.ricciSize (d.datum ⟨b,hb'⟩).metric univ).toReal| ≤ ε := by
  obtain ⟨G,hG,he⟩ := H.bounded_metric 0
  rw [Connection.Buffer.Path,if_neg H.lt.ne] at hG
  obtain ⟨δ₁,hδ₁,h₁⟩ := Metric.continuousWithinAt_iff.mp (hG.continuousOn b hb) ε hε
  obtain ⟨hf,hN⟩ := H.ricci
  have hN' : Continuous fun s : Icc 0 a =>
      (Harmonic.ricciSize (d.space.slab.slice_metric ⟨s,H.subset s.property⟩) univ).toReal :=
    continuous_iff_continuousAt.mpr fun s =>
      (ENNReal.tendsto_toReal (hf s).ne).comp hN.continuousAt
  obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.continuous_iff.mp hN' ⟨b,hb⟩ ε hε
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun s hs hd => ⟨fun x => ?_,fun hs' hb' => ?_⟩⟩
  · have h₃ := h₁ hs (show dist s b < δ₁ from hd.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at h₃
    have h₄ : components (LowReference.chartMetric d C.x s) x -
        components (LowReference.chartMetric d C.x b) x =
          Connection.Buffer.Cb.field (G s - G b) x :=
      congrArg₂ (· - ·) (congrFun (he s hs) x).symm (congrFun (he b hb) x).symm
    rw [h₄]
    exact (Connection.Buffer.Cb.norm_le (G s - G b) x).trans h₃.le
  · have h₃ := (h₂ ⟨s,hs⟩ (show dist s b < δ₂ from hd.trans_le (min_le_right _ _))).le
    have h₄ (r : J) : Harmonic.ricciSize (d.datum r).metric univ =
        Harmonic.ricciSize (d.space.slab.slice_metric r) univ :=
      ricci_borel (N := Leaf J.toDomain t r) (d.space.slab.slice_metric r)
        (d.datum r).instBorelSpaceM inferInstance
    rw [h₄,h₄]
    exact ⟨hf ⟨s,hs⟩,h₃⟩

/-- **Lemma** `st:a20-reference-buffer:coefficients`. The development is smooth, admissible and
contains the times `[0,c)`, on which the second form is bounded by `K₀` and the intrinsic size of
order q by `B q`. If the metric in the coordinates x is l-comparable with the Euclidean metric and
the Ricci norm is at most K at zero and at every time before b, there is a coefficient record on
`[0,b+r]` with the comparison constant `2l` and the slice constants `(4/√3)(2l)^{3/2}` and
`max 1 (2K)`. The metric and the lapse have smooth local extensions at every point of the closed
window, and the same record holds on every compact subinterval of positive length. -/
theorem coefficients (hd : d.Smooth) (hm : d.Admissible) {b c K₀ l K : ℝ} {B : ℕ → ℝ}
    (hJ : Ico 0 c ⊆ J.carrier) (hK₀ : 0 ≤ K₀) (hB : ∀ q, 0 ≤ B q)
    (hk : ∀ s : J, s.val < c → eLpNorm (d.secondLength s) ⊤ (d.volume s) ≤ ENNReal.ofReal K₀)
    (hp : ∀ s : J, s.val < c → ∀ q, d.leafSize s q ≤ ENNReal.ofReal (B q))
    (hb : b ∈ Ico 0 c) (hl : 1 ≤ l) (hK : 0 < K)
    (h₀ : ∀ s : J, s.val = 0 ∨ s.val < b →
      Comparable (LowReference.chartMetric d C.x s.val) l ∧ IsRicci (d.datum s).metric K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ min ((c-b)/4) (1/4) ∧ ∃ w : WindowConstants,
      w.Λ = 2*l ∧ w.C_S = 4/√3 * (2*l)^(3/2:ℝ) ∧ w.K = max 1 (2*K) ∧
      CoefficientWindow C d 0 (b+r) w ∧
      ChartSmooth (window 0 (b+r))
        (fun z => components (LowReference.chartMetric d C.x z.1) z.2) ∧
      ChartSmooth (window 0 (b+r)) (fun z => LowReference.chartLapse I h t F C.x z.1 z.2) ∧
      ∀ s u : ℝ, s < u → Icc s u ⊆ Icc 0 (b+r) → CoefficientWindow C d s u w := by
  obtain ⟨hb₀,hbc⟩ := hb
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨a,ha⟩ : ∃ a : ℝ, a = (b+c)/2 := ⟨_,rfl⟩
  have ha₀ : 0 < a := by linarith
  have hba : b ≤ a := by linarith
  obtain ⟨ν,H⟩ := crossing_exists C d hd hm hJ hK₀ hB
    (fun s hs => (leaf_sup d s).symm.trans_le (hk s hs)) hp ha₀ (by linarith)
  obtain ⟨δ,hδ,hn⟩ := paths_near C d H ⟨hb₀,hba⟩ (ε := min (4*l)⁻¹ (K/2)) (by positivity)
  obtain ⟨r,hr,hr₁,hr₂⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ min ((c-b)/4) (1/4) ∧ r < δ :=
    ⟨min (min ((c-b)/4) (1/4)) (δ/2),lt_min (lt_min (by linarith) (by norm_num)) (half_pos hδ),
      min_le_left _ _,(min_le_right _ _).trans_lt (half_lt_self hδ)⟩
  have hra : b + r ≤ a := by linarith [hr₁.trans (min_le_left _ _)]
  have hsub : Icc 0 (b+r) ⊆ Icc 0 a := Icc_subset_Icc_right hra
  have hpos : 0 < b + r := by linarith
  have key (s : J) (hs : s.val ∈ Icc 0 (b+r)) :
      Comparable (LowReference.chartMetric d C.x s.val) (2*l) ∧
        IsRicci (d.datum s).metric (max 1 (2*K)) := by
    by_cases hc : s.val = 0 ∨ s.val < b
    · obtain ⟨h₁,h₂⟩ := h₀ s hc
      exact ⟨comparable_mono hl₀ (by linarith) h₁,h₂.trans (ENNReal.ofReal_le_ofReal
        ((by linarith : K ≤ 2*K).trans (le_max_right _ _)))⟩
    push Not at hc
    obtain ⟨q,hq,hqc,hqd⟩ : ∃ q ∈ Icc 0 a, (q = 0 ∨ q < b) ∧ |q - b| < δ := by
      refine ⟨max 0 (b-r),⟨le_max_left _ _,max_le ha₀.le (by linarith)⟩,?_,?_⟩
      · rcases le_total (b-r) 0 with h | h
        · exact Or.inl (max_eq_left h)
        · exact Or.inr ((max_eq_right h).trans_lt (by linarith))
      · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (max_le hb₀ (by linarith)))]
        linarith [le_max_right 0 (b-r)]
    have hsd : |s.val - b| < δ := by
      rw [abs_of_nonneg (by linarith [hc.2])]
      linarith [hs.2]
    obtain ⟨h₁,h₂⟩ := h₀ ⟨q,H.subset hq⟩ hqc
    obtain ⟨h₃,h₄⟩ := hn s.val (hsub hs) hsd
    obtain ⟨h₅,h₆⟩ := hn q hq hqd
    have hb' : b ∈ J.carrier := H.subset ⟨hb₀,hba⟩
    constructor
    · refine comparable_near hl h₁ fun x => ?_
      have h₇ := h₅ x
      rw [norm_sub_rev] at h₇
      have h₈ : (2*l)⁻¹ = (4*l)⁻¹ + (4*l)⁻¹ := by
        field_simp
        norm_num
      rw [h₈]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
        ((h₃ x).trans (min_le_left _ _)) (h₇.trans (min_le_left _ _)))
    · obtain ⟨h₇,h₈⟩ := h₄ s.property hb'
      have h₉ := (h₆ (H.subset hq) hb').2
      have h₁₀ := ENNReal.toReal_le_of_le_ofReal hK.le h₂
      have hε : min (4*l)⁻¹ (K/2) ≤ K/2 := min_le_right _ _
      refine ((ENNReal.ofReal_toReal h₇.ne).symm.trans_le (ENNReal.ofReal_le_ofReal
        (le_trans ?_ (le_max_right 1 (2*K)))))
      linarith [(abs_le.mp h₈).2,(abs_le.mp h₉).1]
  obtain ⟨Hs,hHs,hsize⟩ := H.window.size_bounded
  have hS : 1 ≤ 4/√3 * (2*l)^(3/2:ℝ) := by
    have h₁ : √3 ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    exact one_le_mul_of_one_le_of_one_le (by rwa [one_le_div (by positivity)])
      (Real.one_le_rpow (by linarith) (by norm_num))
  let w : WindowConstants := {
    Λ := 2*l
    C_S := 4/√3 * (2*l)^(3/2:ℝ)
    K := max 1 (2*K)
    C_A := exhaustionConstant (2*l)
    ν := ν
    H := Hs
    one_le := by linarith
    one_le_S := hS
    one_le_K := le_max_left _ _
    one_le_A := le_max_left _ _
    lower := H.lower
    nonneg := hHs }
  have H' := H.shorten hpos hsub
  have hc (s : ℝ) (hs : s ∈ Icc 0 (b+r)) := (key ⟨s,H.subset (hsub hs)⟩ hs).1
  have W : CoefficientWindow C d 0 (b+r) w := {
    one_le := by change 1 ≤ 2*l; linarith
    lower := H'.lower
    comparable := hc
    lapse := H'.lapse
    bounded_metric := H'.bounded_metric
    bounded_inverse := H'.bounded_inverse
    bounded_lapse := H'.bounded_lapse
    bounded_reciprocal := H'.bounded_reciprocal
    metric_path := H'.metric_path
    lapse_path := H'.lapse_path
    second_path := H'.second_path
    tail := H'.tail
    smooth := hd
    admissible := hm
    lt := hpos
    subset := H'.subset
    sobolev := fun s hs => (leaf_slices C d s (by linarith) (hc s.val hs)).1
    ricci := fun s hs => (key s hs).2
    exhausted := fun s hs => (leaf_slices C d s (by linarith) (hc s.val hs)).2
    size := fun s hs => hsize s.val (hsub hs) }
  obtain ⟨h₁,-,h₂⟩ := chart_joint C d hd
  have hw : window 0 (b+r) ⊆ J.carrier ×ˢ univ := prod_mono H'.subset Subset.rfl
  exact ⟨r,hr,hr₁,w,rfl,rfl,rfl,W,(LowReference.smooth_iff hpos).mpr (h₁.mono hw),
    (LowReference.smooth_iff hpos).mpr (h₂.mono hw),fun s u hsu hs => W.restrict hsu hs⟩

end Development

end Curvature.Terminal.Entry
