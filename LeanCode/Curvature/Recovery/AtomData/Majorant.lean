import Curvature.Recovery.MixedProduct
import Curvature.Recovery.Remainder.ForcingData

/-!
# The integrated source norms on cuts

For Lemma `st:fd179-1:atoms`. The function `𝓛_j(I) = ∑_{|W|=j} ∫_I ‖dF_W(t)‖_{2,t} dt` of the closed
cuts, with `F_W = □(d_W B)`, vanishes on single times and is additive on adjacent cuts, since a
time is null. The lapse is at least `1/2`, so Hölder's inequality in time gives
`𝓛_j(I) ≤ √(2(b-a)) J_j(I)`. If `J_j` is finite on the whole product, then `𝓛_j` is a finite real
function of the cuts. It does not depend on any choice of coefficient families.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Harmonic (X)
open LowReference (whole)
open SliceMeasurable (timeMeasure)

/-! ### Integrals over adjacent intervals -/

theorem time_null (J : Time.Interval) (b : ℝ) : timeMeasure J (Subtype.val ⁻¹' {b}) = 0 := by
  rw [timeMeasure,(MeasurableEmbedding.subtype_coe J.connected.measurableSet).comap_apply]
  exact measure_mono_null (image_preimage_subset _ _) (measure_singleton b)

section Leaves

variable {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)] {M κ : Type*}
  [Fintype κ] (ℓ : Leaves J P M) {U : M → κ → ℝ}

/-- The integral of a leaf norm over two adjacent closed intervals. -/
theorem Leaves.mixed_adjacent {K₁ K₂ K : ClosedCut J} (h : K₁.right = K₂.left)
    (hl : K.left = K₁.left) (hr : K.right = K₂.right) (p : ℝ≥0∞) :
    (ℓ.cut (K := K.interval) K.subset).mixed 1 p U =
      (ℓ.cut (K := K₁.interval) K₁.subset).mixed 1 p U +
        (ℓ.cut (K := K₂.interval) K₂.subset).mixed 1 p U := by
  have hs : (Subtype.val ⁻¹' Icc K.left K.right : Set J) =
      Subtype.val ⁻¹' Icc K₁.left K₁.right ∪ Subtype.val ⁻¹' Icc K₂.left K₂.right := by
    rw [← preimage_union,h,Icc_union_Icc_eq_Icc (h ▸ K₁.le) K₂.le,hl,hr]
  have hd : AEDisjoint (timeMeasure J) (Subtype.val ⁻¹' Icc K₁.left K₁.right : Set J)
      (Subtype.val ⁻¹' Icc K₂.left K₂.right) := by
    refine measure_mono_null (fun s hs => ?_) (time_null J K₂.left)
    exact le_antisymm (h ▸ hs.1.2) hs.2.1
  have hm : MeasurableSet (Subtype.val ⁻¹' Icc K₂.left K₂.right : Set J) :=
    measurable_subtype_coe measurableSet_Icc
  rw [Leaves.mixed_cut,Leaves.mixed_cut,Leaves.mixed_cut]
  simp only [eLpNorm_one_eq_lintegral_enorm]
  rw [hs,Measure.restrict_union₀ hd hm.nullMeasurableSet,lintegral_add_measure]

/-- Hölder's inequality in time on an interval of the length `ℓ`, for the lapse at least `1/2` -/
theorem Leaves.mixed_one_le {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)]
    [MeasurableSpace M] {ℓ : Leaves J P M} (hℓ : ℓ.Borel) (hU : Measurable U)
    (hn : ∀ s x, ℓ.lapse (ℓ.map s x) ∈ Icc (1/2) 1) {d : ℝ}
    (hd : volume J.carrier = ENNReal.ofReal d) (h₀ : 0 ≤ d) :
    ℓ.mixed 1 2 U ≤ ENNReal.ofReal √(2 * d) * ℓ.bulk U := by
  have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := timeMeasure J) one_le_two
    (hℓ.slice hU 2).aestronglyMeasurable
  rw [Leaves.time_univ,hd] at h₁
  have h₂ : ENNReal.ofReal d ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal) =
      ENNReal.ofReal √d := by
    rw [Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_nonneg h₀ (by norm_num)]
    norm_num
  rw [h₂] at h₁
  have h₃ := (ℓ.bulk_bounds hn U).1
  have h₄ : ENNReal.ofReal √(2 * d) * ENNReal.ofReal √(1/2) = ENNReal.ofReal √d := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← Real.sqrt_mul (by positivity)]
    congr 2
    ring
  calc ℓ.mixed 1 2 U ≤ ℓ.mixed 2 2 U * ENNReal.ofReal √d := h₁
    _ = ENNReal.ofReal √(2 * d) * (ENNReal.ofReal √(1/2) * ℓ.mixed 2 2 U) := by
      rw [← mul_assoc,h₄,mul_comm]
    _ ≤ _ := mul_le_mul_right h₃ _

end Leaves

/-! ### The function `𝓛_j` -/

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} (P : FramedProduct C 0 S Λ) (B : Cartan.Potential I M)

/-- `∑_{|W|=j} ∫_I ‖dF_W(t)‖_{2,t} dt` in `[0,∞]`, with `F_W = □(d_W B)` -/
def sourceIntegral (j : ℕ) (K : ClosedCut P.J) : ℝ≥0∞ := ∑ w : Fin j → Fin 3,
  (P.slab.over K).mixed 1 2 (grad C (waveWord C (matrices B.B) (List.ofFn w)))

/-- `𝓛_j(I)` as a real number -/
def sourceCost (j : ℕ) (K : ClosedCut P.J) : ℝ := (sourceIntegral P B j K).toReal

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem potential_smooth (B : Cartan.Potential I M) : SmoothArray I (matrices B.B) :=
  fun a => B.smooth a.1 a.2.1 a.2.2

theorem word_smooth {j : ℕ} (w : Fin j → Fin 3) :
    SmoothArray I (grad C (waveWord C (matrices B.B) (List.ofFn w))) :=
  ((potential_smooth B).waveWord (List.ofFn w)).grad

theorem sourceIntegral_point (j : ℕ) (s : P.J) : sourceIntegral P B j (.point s) = 0 :=
  Finset.sum_eq_zero fun _ _ => (P.slab.over_point s _ _ _).1

theorem sourceIntegral_add (j : ℕ) {K₁ K₂ K : ClosedCut P.J} (h : K₁.right = K₂.left)
    (hl : K.left = K₁.left) (hr : K.right = K₂.right) :
    sourceIntegral P B j K = sourceIntegral P B j K₁ + sourceIntegral P B j K₂ := by
  rw [sourceIntegral,sourceIntegral,sourceIntegral,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => P.slab.leaves.mixed_adjacent h hl hr 2

variable [MeasurableSpace M] [BorelSpace M]

/-- `𝓛_j(I) ≤ √(2(b-a)) J_j(I)` in `[0,∞]` -/
theorem sourceIntegral_le (j : ℕ) (K : ClosedCut P.J) : sourceIntegral P B j K ≤
    ENNReal.ofReal √(2 * (K.right - K.left)) * P.slab.sizeJ K B j := by
  haveI := P.secondCountable
  rw [sourceIntegral,FramedSlab.sizeJ,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  exact Leaves.mixed_one_le (P.slab.borel.cut (K := K.interval) K.subset)
    (word_smooth B w).measurable (fun s x => P.lapse_range _) Real.volume_Icc
      (sub_nonneg.mpr K.le)

variable {P B} {j : ℕ} (hJ : P.slab.sizeJ (whole P) B j < ⊤)
include hJ

/-- If `J_j` is finite on the whole product, then the integrals are finite on every cut. -/
theorem sourceIntegral_lt_top (K : ClosedCut P.J) : sourceIntegral P B j K < ⊤ := by
  haveI := P.secondCountable
  exact (sourceIntegral_le P B j K).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((P.slab.sizeJ_nested P.long (K' := whole P) K.subset B j).trans_lt hJ))

theorem sourceCost_eq (K : ClosedCut P.J) :
    ENNReal.ofReal (sourceCost P B j K) = sourceIntegral P B j K :=
  ENNReal.ofReal_toReal (sourceIntegral_lt_top hJ K).ne

/-- `𝓛_j` is a finite nonnegative function of the closed cuts. It is additive on adjacent cuts and
vanishes on single times. -/
theorem sourceCost_additive : CutAdditive (sourceCost P B j) where
  nonneg K := ENNReal.toReal_nonneg
  point s := by rw [sourceCost,sourceIntegral_point,ENNReal.toReal_zero]
  add K₁ K₂ K h hl hr := by
    rw [sourceCost,sourceIntegral_add P B j h hl hr,ENNReal.toReal_add
      (sourceIntegral_lt_top hJ K₁).ne (sourceIntegral_lt_top hJ K₂).ne]
    rfl

/-- The bound `𝓛_j(I) ≤ √(2(b-a)) J_j(I)` of a recovery interval -/
theorem sourceCost_le (K : ClosedCut P.J) : ENNReal.ofReal (sourceCost P B j K) ≤
    ENNReal.ofReal √(2 * (K.right - K.left)) * P.slab.sizeJ K B j :=
  (sourceCost_eq hJ K).trans_le (sourceIntegral_le P B j K)

end Curvature.Recovery
