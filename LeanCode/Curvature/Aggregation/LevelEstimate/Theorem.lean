import Curvature.Aggregation.LevelEstimate.Sections

/-!
# A level estimate with a common coefficient

Part 14, `opt:level`. Let `Z = [0,S] × ℝ²` with `dz = dt dy`, let `W(v,z)` be Borel with
`‖W(v,·)‖_{L²(Z)} ≤ E` at every level `v`, and let `s_j`, `0 ≤ j ≤ n`, be continuous tests with
continuous level derivatives, vanishing for large `|v|` or `|y|` uniformly in `t`. For `q_j` in
`L²([2^j,2^{j+1}])` put `F_j(v) = ∫ e^{iλv} q_j(λ) dλ` and `B_j(v) = ∫_Z W(v,z) conj(s_j(v,z)) dz`.
Then `|∑ ∫ F_j B_j dv| ≤ 32 √(3π) E (∑ ‖q_j‖²)^{1/2} (‖max_j |s_j|‖² + ∑ 4^{-j} ‖∂_v s_j‖²)^{1/2}`
with the norms of the tests in `L²(dv dz)`. The labels `y` may lie in any Euclidean space, and
nothing is assumed about the tests for `t` outside `[0,S]`.
-/

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped ENNReal Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Aggregation.LevelEstimate

open ScalarSmoothing (len)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {S : ℝ}

/-- The part of the points `(v,(t,y))` with `0 ≤ t ≤ S`. -/
def closedPart (Y : Type*) (S : ℝ) : Set (ℝ × (ℝ × Y)) := {p | p.2.1 ∈ Icc (0:ℝ) S}

theorem closedPart_measurable {X : Type*} [MeasurableSpace X] {S : ℝ} :
    MeasurableSet (closedPart X S) :=
  measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The level derivative vanishes where the test does. -/
theorem derivative_zero {s s' : ℝ × (ℝ × Y) → ℂ} {R : ℝ} {z : ℝ × Y}
    (hd : ∀ v, HasDerivAt (fun v => s (v,z)) (s' (v,z)) v)
    (hc : ∀ v, (R < |v| ∨ R < ‖z.2‖) → s (v,z) = 0) (v : ℝ) (hv : R < |v| ∨ R < ‖z.2‖) :
    s' (v,z) = 0 := by
  have h₁ : (fun v => s (v,z)) =ᶠ[𝓝 v] fun _ => 0 := by
    rcases hv with hv | hv
    · filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hv] with w hw
      exact hc w (.inl hw)
    · exact .of_forall fun w => hc w (.inr hv)
  exact (hd v).unique ((hasDerivAt_const v (0:ℂ)).congr_of_eventuallyEq h₁)

/-- A continuous test on the closed slab, extended by zero, is a Borel test. -/
theorem test_of_continuous {s s' : ℝ × (ℝ × Y) → ℂ} (hs : ContinuousOn s (closedPart Y S))
    (hs' : ContinuousOn s' (closedPart Y S))
    (hd : ∀ v (z : ℝ × Y), z.1 ∈ Icc (0:ℝ) S → HasDerivAt (fun v => s (v,z)) (s' (v,z)) v)
    (hc : ∃ R : ℝ, ∀ v (z : ℝ × Y), z.1 ∈ Icc (0:ℝ) S → (R < |v| ∨ R < ‖z.2‖) → s (v,z) = 0) :
    Test ((volume.restrict (Icc (0:ℝ) S)).prod (volume : Measure Y))
      ((closedPart Y S).indicator s) ((closedPart Y S).indicator s') := by
  classical
  obtain ⟨R,hR⟩ := hc
  have hm (f : ℝ × (ℝ × Y) → ℂ) (hf : ContinuousOn f (closedPart Y S)) :
      Measurable ((closedPart Y S).indicator f) := by
    rw [← piecewise_eq_indicator]
    exact hf.measurable_piecewise continuousOn_const closedPart_measurable
  have hR' (v : ℝ) (z : ℝ × Y) (hz : z.1 ∈ Icc (0:ℝ) S) (hv : R < |v| ∨ R < ‖z.2‖) :
      s' (v,z) = 0 := derivative_zero (fun v => hd v z hz) (fun v => hR v z hz) v hv
  let Q : Set (ℝ × (ℝ × Y)) := Icc (-R) R ×ˢ (Icc (0:ℝ) S ×ˢ closedBall 0 R)
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 R))
  have hQs : Q ⊆ closedPart Y S := fun p hp => hp.2.1
  obtain ⟨K₁,hK₁⟩ := hQ.exists_bound_of_continuousOn (hs.mono hQs)
  obtain ⟨K₂,hK₂⟩ := hQ.exists_bound_of_continuousOn (hs'.mono hQs)
  have hb (f : ℝ × (ℝ × Y) → ℂ) (K : ℝ) (hK : ∀ p ∈ Q, ‖f p‖ ≤ K)
      (hf : ∀ v (z : ℝ × Y), z.1 ∈ Icc (0:ℝ) S → (R < |v| ∨ R < ‖z.2‖) → f (v,z) = 0)
      (p : ℝ × (ℝ × Y)) : ‖(closedPart Y S).indicator f p‖ ≤ max 0 K := by
    by_cases hp : p ∈ closedPart Y S
    · rw [indicator_of_mem hp]
      by_cases hq : p ∈ Q
      · exact (hK p hq).trans (le_max_right _ _)
      · have h₁ : R < |p.1| ∨ R < ‖p.2.2‖ := by
          by_contra! h
          exact hq ⟨abs_le.mp h.1,hp,mem_closedBall_zero_iff.mpr h.2⟩
        rw [show f p = 0 from hf p.1 p.2 hp h₁,norm_zero]
        exact le_max_left _ _
    · rw [indicator_of_notMem hp,norm_zero]
      exact le_max_left _ _
  refine ⟨hm s hs,hm s' hs',fun v z => ?_,R,max (max 0 K₁) (max 0 K₂),
    Icc (0:ℝ) S ×ˢ closedBall 0 R,measurableSet_Icc.prod measurableSet_closedBall,?_,
    fun v z => ⟨(hb s K₁ hK₁ hR (v,z)).trans (le_max_left _ _),
      (hb s' K₂ hK₂ hR' (v,z)).trans (le_max_right _ _)⟩,fun v z hv => ?_⟩
  · by_cases hz : z.1 ∈ Icc (0:ℝ) S
    · have h₁ (f : ℝ × (ℝ × Y) → ℂ) (v : ℝ) : (closedPart Y S).indicator f (v,z) = f (v,z) :=
        indicator_of_mem (show (v,z) ∈ closedPart Y S from hz) f
      simp only [h₁]
      exact hd v z hz
    · have h₁ (f : ℝ × (ℝ × Y) → ℂ) (v : ℝ) : (closedPart Y S).indicator f (v,z) = 0 :=
        indicator_of_notMem (show (v,z) ∉ closedPart Y S from hz) f
      simp only [h₁]
      exact hasDerivAt_const v 0
  · rw [Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ measure_closedBall_lt_top.ne
    exact measure_ne_top _ _
  · by_cases hz : (v,z) ∈ closedPart Y S
    · have h₁ : R < |v| ∨ R < ‖z.2‖ := by
        refine hv.imp id fun h => ?_
        by_contra! h'
        exact h ⟨hz,mem_closedBall_zero_iff.mpr h'⟩
      rw [indicator_of_mem hz,indicator_of_mem hz]
      exact ⟨hR v z hz h₁,hR' v z hz h₁⟩
    · rw [indicator_of_notMem hz,indicator_of_notMem hz]
      exact ⟨rfl,rfl⟩

/-- Lemma `opt:level`, a level estimate with a common coefficient. -/
theorem level_estimate {E : ℝ} (hE : 0 ≤ E) (n : ℕ) {W : ℝ × (ℝ × Y) → ℂ} (hW : Measurable W)
    (hWE : ∀ v, eLpNorm (fun z => W (v,z)) 2 ((volume.restrict (Icc (0:ℝ) S)).prod volume) ≤
      ENNReal.ofReal E)
    {s s' : ℕ → ℝ × (ℝ × Y) → ℂ}
    (hs : ∀ j ≤ n, ContinuousOn (s j) {p | p.2.1 ∈ Icc (0:ℝ) S})
    (hs' : ∀ j ≤ n, ContinuousOn (s' j) {p | p.2.1 ∈ Icc (0:ℝ) S})
    (hd : ∀ j ≤ n, ∀ v (z : ℝ × Y), z.1 ∈ Icc (0:ℝ) S →
      HasDerivAt (fun v => s j (v,z)) (s' j (v,z)) v)
    (hc : ∀ j ≤ n, ∃ R : ℝ, ∀ v (z : ℝ × Y), z.1 ∈ Icc (0:ℝ) S → (R < |v| ∨ R < ‖z.2‖) →
      s j (v,z) = 0)
    {q : ℕ → ℝ → ℂ}
    (hq : ∀ j ≤ n, MemLp (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1))))) :
    ‖∑ j ∈ Finset.range (n + 1), ∫ v : ℝ,
        (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)), Complex.exp (Complex.I * l * v) * q j l) *
          ∫ z, W (v,z) * conj (s j (v,z)) ∂((volume.restrict (Icc (0:ℝ) S)).prod volume)‖ₑ ≤
      ENNReal.ofReal (32 * √(3 * π) * E) *
        (∑ j ∈ Finset.range (n + 1),
          eLpNorm (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))) ^ 2) ^ (1 / 2 : ℝ) *
        (eLpNorm (fun p => ⨆ j ∈ Finset.range (n + 1), ‖s j p‖ₑ) 2
            ((volume : Measure ℝ).prod ((volume.restrict (Icc (0:ℝ) S)).prod volume)) ^ 2 +
          ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) * eLpNorm (s' j) 2
            ((volume : Measure ℝ).prod ((volume.restrict (Icc (0:ℝ) S)).prod volume)) ^ 2) ^
          (1 / 2 : ℝ) := by
  set ν : Measure (ℝ × Y) := (volume.restrict (Icc (0:ℝ) S)).prod volume
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have hz : ∀ᵐ z ∂ν, z.1 ∈ Icc (0:ℝ) S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hp : ∀ᵐ p ∂(volume : Measure ℝ).prod ν, p ∈ closedPart Y S :=
    Measure.quasiMeasurePreserving_snd.ae hz
  have h₁ := test_estimate (ν := ν) hE hW hWE (s := fun j => (closedPart Y S).indicator (s j))
    (s' := fun j => (closedPart Y S).indicator (s' j))
    (fun j hj => test_of_continuous (hs j hj) (hs' j hj) (hd j hj) (hc j hj)) hq
  have h₂ (j : ℕ) (v : ℝ) : ∫ z, W (v,z) * conj ((closedPart Y S).indicator (s j) (v,z)) ∂ν =
      ∫ z, W (v,z) * conj (s j (v,z)) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hz] with z hz
    rw [indicator_of_mem (show (v,z) ∈ closedPart Y S from hz)]
  have h₃ : eLpNorm (fun p => ⨆ j ∈ Finset.range (n + 1),
      ‖(closedPart Y S).indicator (s j) p‖ₑ) 2 ((volume : Measure ℝ).prod ν) =
        eLpNorm (fun p => ⨆ j ∈ Finset.range (n + 1), ‖s j p‖ₑ) 2
          ((volume : Measure ℝ).prod ν) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hp] with p hp
    simp only [indicator_of_mem hp]
  have h₄ (j : ℕ) : eLpNorm ((closedPart Y S).indicator (s' j)) 2 ((volume : Measure ℝ).prod ν) =
      eLpNorm (s' j) 2 ((volume : Measure ℝ).prod ν) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hp] with p hp
    rw [indicator_of_mem hp]
  simp only [h₂,h₃,h₄] at h₁
  exact h₁

end Curvature.Aggregation.LevelEstimate
