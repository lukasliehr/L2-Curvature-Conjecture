import Curvature.Recovery.Remainder.CutRecovery

/-!
# The low estimates and nested cuts for the forcing datum

For Lemma `st:fd179-1:forcing`. The fields (a) and (b) of the low estimates bound the sums in item
(ii) of the reference forcing datum `st:fd178-1:datum` on every cut of positive length, by
`2 C_l η`, `5 C_l η`, `5 C_l η` and `3 C_l η²`. The supremum of the acceleration over all points is
the essential supremum for `dV`. The bulk norms of smooth arrays on nested cuts are ordered by
inclusion.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm)
open Harmonic (X)
open LowReference (LowEstimates whole whole_mixed)

/-! ### Bulk norms on nested cuts -/

section Nested

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (h : FramedSlab C J P j) (hJ : Long J) {K K' : ClosedCut J}
  (hK : Icc K.left K.right ⊆ Icc K'.left K'.right)

include hJ hK

/-- The norms in `L²(dV)` of a smooth array are ordered by inclusion of the cuts. -/
theorem FramedSlab.bulk_nested {κ : Type*} [Fintype κ] {U : M → κ → ℝ} (hU : SmoothArray I U) :
    (h.over K).bulk U ≤ (h.over K').bulk U := by
  have hm : Measurable U := hU.measurable
  have hs : t ⁻¹' Icc K.left K.right ⊆ t ⁻¹' Icc K'.left K'.right := preimage_mono hK
  exact (h.bulk_over hJ K hm).trans_le ((eLpNorm_mono_measure _
    (Measure.restrict_mono hs le_rfl)).trans_eq (h.bulk_over hJ K' hm).symm)

/-- The extended quantity `J_m` is monotone on nested cuts. -/
theorem FramedSlab.sizeJ_nested (B : Cartan.Potential I M) (m : ℕ) :
    h.sizeJ K B m ≤ h.sizeJ K' B m := by
  have hB : SmoothArray I (matrices B.B) := fun a => B.smooth a.1 a.2.1 a.2.2
  refine Finset.sum_le_sum fun w _ => ?_
  have hw : SmoothArray I (grad C (waveWord C (matrices B.B) (List.ofFn w))) :=
    (hB.waveWord (List.ofFn w)).grad
  exact h.bulk_nested hJ hK hw

end Nested

/-- The norm of a smaller intersection is smaller. -/
theorem Leaves.meet_sublist {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)]
    {M κ : Type*} [Fintype κ] (ℓ : Leaves J P M) (U : M → κ → ℝ) {ps qs : List ℝ≥0∞}
    (h : ps.Sublist qs) (s : J) : ℓ.meet U ps s ≤ ℓ.meet U qs s :=
  (h.map _).sum_le_sum fun _ _ => zero_le

/-! ### The low estimates on a cut -/

/-- One summand is at most the whole sum in `[0,∞]`. -/
local macro "summand" : tactic => `(tactic| repeat first
  | with_reducible exact le_rfl
  | with_reducible_and_instances exact le_add_self
  | refine le_trans ?_ le_self_add)

section Low

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S : ℝ} {P : FramedProduct C 0 S 2} {B : Cartan.Potential I M}
  {Φ : FaceFamily I g t} {c η : ℝ} (h : LowEstimates P B Φ c η) (K : ClosedCut P.J)

include h

private theorem scale : 0 ≤ c * η ∧ ENNReal.ofReal (c * η ^ 2) ≤ ENNReal.ofReal (c * η) := by
  have hc : 0 ≤ c := zero_le_one.trans h.one_le
  have h₀ : 0 ≤ c * η := mul_nonneg hc h.positive.le
  refine ⟨h₀,ENNReal.ofReal_le_ofReal ?_⟩
  nlinarith [h.small,h.positive.le]

/-- `D_0(a) + N_0 ≤ 2 C_l η` on a cut `[a,b]` -/
theorem low_fields : P.slab.sizeD K η 0 + P.slab.sizeN K B 0 ≤ ENNReal.ofReal (2 * c * η) := by
  have h₀ := (scale h).1
  have h₁ : P.slab.sizeD K η 0 ≤ ENNReal.ofReal (c * η) :=
    le_trans (by unfold FramedSlab.sizeD; summand) (h.product.leaf K.start)
  have h₂ : P.slab.sizeN K B 0 ≤ ENNReal.ofReal (c * η) :=
    (sizeN_whole P B K 0).trans (le_self_add.trans h.wave.energy)
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add h₀ h₀]
  ring_nf

private theorem five {x₁ x₂ x₃ x₄ x₅ : ℝ≥0∞} (h₁ : x₁ ≤ ENNReal.ofReal (c * η))
    (h₂ : x₂ ≤ ENNReal.ofReal (c * η)) (h₃ : x₃ ≤ ENNReal.ofReal (c * η))
    (h₄ : x₄ ≤ ENNReal.ofReal (c * η)) (h₅ : x₅ ≤ ENNReal.ofReal (c * η)) :
    x₁ + x₂ + x₃ + x₄ + x₅ ≤ ENNReal.ofReal (5 * c * η) := by
  have h₀ := (scale h).1
  refine (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans_eq ?_
  rw [← ENNReal.ofReal_add h₀ h₀,← ENNReal.ofReal_add (by positivity) h₀,
    ← ENNReal.ofReal_add (by positivity) h₀,← ENNReal.ofReal_add (by positivity) h₀]
  ring_nf

/-- The second line of item (ii) of the forcing datum, with the constant `5 C_l` -/
theorem low_coefficients : (P.slab.over K).mixedMeet (spatialField C) ⊤ [2,6] +
    (P.slab.over K).mixed ⊤ 6 (temporalField C) +
    (P.slab.over K).mixedMeet (grad C (temporalField C)) ⊤ [2,3] +
    (P.slab.over K).mixedMeet (grad C (matrices B.B)) ⊤ [2,6] +
    (P.slab.over K).mixed ⊤ 6 (time C (matrices B.B)) ≤ ENNReal.ofReal (5 * c * η) := by
  have hη := (scale h).2
  have k₁ (s : P.J) : P.slab.leaves.meet (spatialField C) [2,6] s ≤ ENNReal.ofReal (c * η) :=
    (P.slab.leaves.meet_sublist _ (qs := [2,3,6]) (.cons_cons _ (.cons _ (.refl _))) s).trans
      (le_trans (by summand) (h.product.leaf s))
  have k₂ (s : P.J) : P.slab.leaves.slice 6 (temporalField C) s ≤ ENNReal.ofReal (c * η) :=
    (P.slab.leaves.slice_le_meet (ps := [4,6]) (by simp) s).trans
      ((le_trans (by summand) (h.product.temporal s)).trans hη)
  have k₃ (s : P.J) : P.slab.leaves.meet (grad C (temporalField C)) [2,3] s ≤
      ENNReal.ofReal (c * η) := (le_trans (by summand) (h.product.temporal s)).trans hη
  have k₄ (s : P.J) : P.slab.leaves.meet (grad C (matrices B.B)) [2,6] s ≤
      ENNReal.ofReal (c * η) := le_trans (by summand) (h.wave.leaf s)
  have k₅ (s : P.J) : P.slab.leaves.slice 6 (time C (matrices B.B)) s ≤ ENNReal.ofReal (c * η) :=
    le_trans (by summand) (h.wave.leaf s)
  exact five h (time_essential_le fun s => k₁ (K.interval.inclusion K.subset s))
    (time_essential_le fun s => k₂ (K.interval.inclusion K.subset s))
    (time_essential_le fun s => k₃ (K.interval.inclusion K.subset s))
    (time_essential_le fun s => k₄ (K.interval.inclusion K.subset s))
    (time_essential_le fun s => k₅ (K.interval.inclusion K.subset s))

variable [MeasurableSpace M] [BorelSpace M] {K} (hK : K.left < K.right)

include hK in
/-- The third line of item (ii) of the forcing datum, with the constant `5 C_l` -/
theorem low_acceleration : P.slab.essTotal K P.long (accelerationField C) +
    (P.slab.over K).mixed ⊤ 2 (accelerationField C) +
    (P.slab.over K).mixed ⊤ 3 (time C (accelerationField C)) +
    (P.slab.over K).mixed 2 ⊤ (temporalField C) +
    (P.slab.over K).mixed 2 (42/13) (time C (temporalField C)) ≤ ENNReal.ofReal (5 * c * η) := by
  haveI := P.secondCountable
  have hη := (scale h).2
  have ha : Continuous (accelerationField C) := (fields_smooth C).2.2.2.2.1.continuous
  have k₀ {p : ℝ≥0∞} (hp : p ∈ [2,3,6,⊤]) (s : P.J) :
      P.slab.leaves.slice p (accelerationField C) s ≤ ENNReal.ofReal (c * η) :=
    (P.slab.leaves.slice_le_meet hp s).trans (le_trans (by summand) (h.product.leaf s))
  have k₁ : P.slab.essTotal K P.long (accelerationField C) ≤ ENNReal.ofReal (c * η) := by
    haveI (s : K.interval) : ((P.slab.over K).measure s).IsOpenPosMeasure :=
      inferInstanceAs (P.slab.leaves.measure (K.interval.inclusion K.subset s)).IsOpenPosMeasure
    rw [P.slab.essTotal_eq K P.long P.chart hK ha,
      ← (P.slab.over K).sup_top fun s => ha.comp (P.slab.level _).smooth.continuous]
    exact iSup_le fun s => k₀ (by simp) (K.interval.inclusion K.subset s)
  have k₃ (s : P.J) : P.slab.leaves.slice 3 (time C (accelerationField C)) s ≤
      ENNReal.ofReal (c * η) := le_trans (by summand) (h.product.leaf s)
  have k₄ : P.slab.leaves.mixed 2 ⊤ (temporalField C) ≤ ENNReal.ofReal (c * η) :=
    (le_trans (by summand) h.product.mixed).trans hη
  have k₅ : P.slab.leaves.mixed 2 (42/13) (time C (temporalField C)) ≤ ENNReal.ofReal (c * η) :=
    (le_trans (by summand) h.product.mixed).trans hη
  exact five h k₁ (time_essential_le fun s => k₀ (by simp) (K.interval.inclusion K.subset s))
    (time_essential_le fun s => k₃ (K.interval.inclusion K.subset s))
    ((P.slab.leaves.mixed_cut_le (K := K.interval) K.subset _ _ _).trans k₄)
    ((P.slab.leaves.mixed_cut_le (K := K.interval) K.subset _ _ _).trans k₅)

/-- The fourth line of item (ii) of the forcing datum, with the constant `3 C_l`. Here
`J₀ = ‖dG‖_{L²(dV)}`. -/
theorem low_remainder : P.slab.sizeR K B 0 + P.slab.sizeK K B + P.slab.sizeG K B 0 +
    (P.slab.over K).mixed 2 6 (waveField C (matrices B.B)) ≤ ENNReal.ofReal (3 * c * η ^ 2) := by
  haveI := P.secondCountable
  have h₀ : 0 ≤ c * η ^ 2 := mul_nonneg (zero_le_one.trans h.one_le) (sq_nonneg η)
  have e₁ (s : P.J) : P.slab.leaves.meet (jet C 1 (curlError C B.B)) [2,3] s =
      P.slab.leaves.meet (grad C (curlError C B.B)) [2,3] s := by
    simp only [Leaves.meet,Leaves.slice,jet_one]
  have k₁ : (P.slab.over K).mixedMeet (jet C 1 (curlError C B.B)) ⊤ [2,3] ≤
      ENNReal.ofReal (c * η ^ 2) := time_essential_le fun s =>
    (e₁ (K.interval.inclusion K.subset s)).trans_le
      (le_self_add.trans (h.wave.error (K.interval.inclusion K.subset s)))
  have k₂ : (P.slab.over K).mixed ⊤ (3/2) (jet C 2 (curlError C B.B)) ≤
      ENNReal.ofReal (c * η ^ 2) := time_essential_le fun s =>
    le_add_self.trans (h.wave.error (K.interval.inclusion K.subset s))
  have hB : SmoothArray I (matrices B.B) := fun a => B.smooth a.1 a.2.1 a.2.2
  have k₃ : P.slab.sizeG K B 0 ≤ P.slab.sizeJ (whole P) B 0 := by
    have e₂ : P.slab.sizeG K B 0 = (P.slab.over K).bulk (grad C (waveField C (matrices B.B))) := by
      change (P.slab.over K).bulk (jet C 1 (waveField C (matrices B.B))) = _
      simp only [Leaves.bulk,jet_one]
    rw [e₂,FramedSlab.sizeJ,Fintype.sum_unique,List.ofFn_zero]
    exact P.slab.bulk_nested P.long K.subset (hB.waveWord []).grad
  have k₄ : P.slab.sizeK K B ≤ P.slab.sizeK (whole P) B := by
    rw [FramedSlab.sizeK,FramedSlab.sizeK,whole_mixed]
    exact P.slab.leaves.mixed_cut_le (K := K.interval) K.subset _ _ _
  have k₅ := add_le_add (add_le_add k₄ k₃)
    (P.slab.leaves.mixed_cut_le (K := K.interval) K.subset 2 6 (waveField C (matrices B.B)))
  rw [P.slab.sizeR_zero]
  calc _ = (P.slab.over K).mixedMeet (jet C 1 (curlError C B.B)) ⊤ [2,3] +
        (P.slab.over K).mixed ⊤ (3/2) (jet C 2 (curlError C B.B)) + (P.slab.sizeK K B +
          P.slab.sizeG K B 0 + (P.slab.over K).mixed 2 6 (waveField C (matrices B.B))) := by ring
    _ ≤ ENNReal.ofReal (c * η ^ 2) + ENNReal.ofReal (c * η ^ 2) + ENNReal.ofReal (c * η ^ 2) :=
        add_le_add (add_le_add k₁ k₂) (k₅.trans h.wave.wave)
    _ = _ := by
        rw [← ENNReal.ofReal_add h₀ h₀,← ENNReal.ofReal_add (by positivity) h₀]
        ring_nf

end Low

end Curvature.Recovery
