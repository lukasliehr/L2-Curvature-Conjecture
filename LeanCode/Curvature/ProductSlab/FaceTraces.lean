import Curvature.ProductSlab.Bracket
import Curvature.ProductSlab.FaceFrame

/-!
# Fourth norms on faces

For `st:fd156-1:screen`. The estimate (ii) on the sections, integrated in time over a face with
`n ≤ 1`, bounds the fourth norm on the face of a smooth function by its slice norms. For finite
arrays the square sum costs the root of the number of entries.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test connection spatialConnectionSq)
open Connection (upperSquares)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S} {b K : ℝ} {f : W.J × Space → ℝ}

theorem fourth_power {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ) :
    eLpNorm f 4 μ ^ 4 = ∫⁻ x, ‖f x‖ₑ ^ 4 ∂μ := by
  have h : (4:ℝ≥0∞).toReal = (4:ℕ) := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),h,← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp

/-- The fourth norm on a face in terms of the slice norms. -/
theorem Face.four_le (H : Face D W) (hD : D.Sections W K) (hn : ∀ q, D.n W q ≤ 1)
    (hf : SmoothScalar A f) {U V : ℝ≥0∞} (hU : U ≠ ⊤) (hV : V ≠ ⊤)
    (h₆ : ∀ t, D.norm W 6 f t ≤ U) (h₂ : ∀ t, D.norm W 2 (gradLen (D.setting W) f) t ≤ V) :
    H.norm 4 f ^ 4 ≤ ENNReal.ofReal K * U ^ 3 * V := by
  have cf := scalar_continuous hf
  rw [Face.norm,fourth_power,H.lintegral_measure (cf.enorm.measurable.pow_const 4)]
  have h (t : W.J) (ht : t.val ∈ Icc H.r H.r') :
      ∫⁻ x, ‖f (t,x)‖ₑ ^ 4 * ENNReal.ofReal (D.n W (t,x)) ∂D.area W H.σ H.θ H.c t ≤
        ENNReal.ofReal K * U ^ 3 * V := by
    have hd : (fun x => Restart.Completed.length (D.form W t x) (fderiv ℝ (fun y => f (t,y)) x)) =
        fun x => gradLen (D.setting W) f (t,x) := funext fun x => (D.gradLen_slice W hf t x).symm
    have H₁ := hD H t ht (fun x => f (t,x)) (slice_contDiff hf t)
      ((h₆ t).trans_lt hU.lt_top) (by rw [hd]; exact (h₂ t).trans_lt hV.lt_top)
    rw [hd,fourth_power] at H₁
    refine (lintegral_mono fun x => mul_le_of_le_one_right'
      (ENNReal.ofReal_le_one.mpr (hn _))).trans (H₁.trans ?_)
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (h₆ t) 3) _) (h₂ t)
  refine (setLIntegral_mono measurable_const fun t ht => h t ht).trans ?_
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right' ((measure_mono (subset_univ _)).trans (W.length_le_one D.le_one))

/-- The fourth norm on a face of an array whose nonzero entries have fourth norm at most B. -/
theorem Face.array_four (H : Face D W) {ι : Type*} [Fintype ι] {u : ι → W.J × Space → ℝ}
    (hu : ∀ i, Continuous (u i)) {B : ℝ≥0∞} (s : Finset ι) (h : ∀ i ∈ s, H.norm 4 (u i) ≤ B)
    (h₀ : ∀ i ∉ s, u i = 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr : (s.card : ℝ) ≤ r ^ 2) :
    H.norm 4 (fun q => √(∑ i, u i q ^ 2)) ≤ ENNReal.ofReal r * B := by
  have H₁ := array_square (μ := H.measure) (fun i => (hu i).aestronglyMeasurable) (q := 2)
    one_le_two
  rw [show (2:ℝ≥0∞) * 2 = 4 by norm_num] at H₁
  refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp (H₁.trans ?_)
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
    rw [h₀ i hi,eLpNorm_zero,zero_pow two_ne_zero]]
  refine (Finset.sum_le_sum fun i hi => pow_le_pow_left' (h i hi) 2).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_pow,← ENNReal.ofReal_pow hr₀,← ENNReal.ofReal_natCast]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _

theorem root_four {κ x c : ℝ≥0∞} (hκ : 1 ≤ κ) (h : x ^ 4 ≤ κ * c ^ 3 * c) : x ≤ κ * c := by
  refine (ENNReal.pow_le_pow_left_iff (n := 4) (by norm_num)).mp (h.trans ?_)
  rw [mul_pow,mul_assoc,← pow_succ]
  exact mul_le_mul_left (le_self_pow hκ (by norm_num)) _

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) (p : M)

/-- An independent entry of a matrix is bounded by the length of its independent entries. -/
theorem entry_sq_le (B : Connection.Mat) {α γ : Fin 4} (h : α < γ) :
    B α γ ^ 2 ≤ upperSquares B := by
  have h₁ : B α γ ^ 2 ≤ ∑ j, if α < j then B α j ^ 2 else 0 := by
    refine le_trans (by rw [if_pos h]) (Finset.single_le_sum
      (f := fun j => if α < j then B α j ^ 2 else 0) (fun j _ => ?_) (Finset.mem_univ γ))
    split_ifs <;> positivity
  refine h₁.trans (Finset.single_le_sum (f := fun i => ∑ j, if i < j then B i j ^ 2 else 0)
    (fun i _ => Finset.sum_nonneg fun j _ => ?_) (Finset.mem_univ α))
  split_ifs <;> positivity

theorem spatial_entry_le (j : Fin 3) {α γ : Fin 4} (h : α < γ) :
    |connection C j.succ p α γ| ≤ spatialLen C p :=
  Real.abs_le_sqrt ((entry_sq_le _ h).trans (Finset.single_le_sum
    (f := fun i : Fin 3 => upperSquares (connection C i.succ p)) (fun _ _ => upperSquares_nonneg _)
    (Finset.mem_univ j)))

theorem temporal_entry_le {α γ : Fin 4} (h : α < γ) :
    |connection C 0 p α γ| ≤ temporalLen C p := Real.abs_le_sqrt (entry_sq_le _ h)

theorem entry_gradLen_le (u : M → Connection.Mat) {α γ : Fin 4} (h : α < γ) :
    gradLen C (fun q => u q α γ) p ^ 2 ≤ Atoms.spatialMatrixDerivativeSq C u p := by
  rw [gradLen,Real.sq_sqrt (arraySq_nonneg _)]
  exact Finset.sum_le_sum fun i _ =>
    entry_sq_le (Connection.matrix (Connection.D I (C.e i.succ)) u p) h

theorem spatial_gradLen_le (j : Fin 3) {α γ : Fin 4} (h : α < γ) :
    gradLen C (fun q => connection C j.succ q α γ) p ≤ spatialGradLen C p :=
  Real.le_sqrt_of_sq_le ((entry_gradLen_le C p (connection C j.succ) h).trans
    (Finset.single_le_sum (f := fun j : Fin 3 =>
      Atoms.spatialMatrixDerivativeSq C (connection C j.succ) p) (fun _ _ =>
        Finset.sum_nonneg fun _ _ => upperSquares_nonneg _) (Finset.mem_univ j)))

theorem temporal_gradLen_le {α γ : Fin 4} (h : α < γ) :
    gradLen C (fun q => connection C 0 q α γ) p ≤ temporalGradLen C p :=
  Real.le_sqrt_of_sq_le (entry_gradLen_le C p (connection C 0) h)

/-- The independent entries as an array over all indices, with zeros on and below the diagonal. -/
def upperEntry (μ : Fin 4) (z : Fin 4 × Fin 4) (q : M) : ℝ :=
  if z.1 < z.2 then connection C μ q z.1 z.2 else 0

theorem upperEntry_continuous (μ : Fin 4) (z : Fin 4 × Fin 4) : Continuous (upperEntry C μ z) := by
  unfold upperEntry
  split_ifs
  · exact scalar_continuous (smooth_connection C μ z.1 z.2)
  · exact continuous_const

theorem upperEntry_sum (μ : Fin 4) :
    ∑ z, upperEntry C μ z p ^ 2 = upperSquares (connection C μ p) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold upperEntry
  dsimp only
  split_ifs <;> simp

end Pointwise

section Coefficients

variable (H : Face D W) (hD : D.Sections W K) (hn : ∀ q, D.n W q ≤ 1) (hK : 1 ≤ K)
    (hc : D.Coefficients W b)
include hD hn hK

theorem Face.component_four (hf : SmoothScalar A f) {U : ℝ≥0∞} (hU : U ≠ ⊤)
    (h₆ : ∀ t, D.norm W 6 f t ≤ U) (h₂ : ∀ t, D.norm W 2 (gradLen (D.setting W) f) t ≤ U) :
    H.norm 4 f ≤ ENNReal.ofReal K * U :=
  root_four (ENNReal.one_le_ofReal.mpr hK) (H.four_le hD hn hf hU hU h₆ h₂)

include hc

theorem Face.spatial_component {j : Fin 3} {α γ : Fin 4} (h : α < γ) :
    H.norm 4 (fun q => connection (D.setting W) j.succ q α γ) ≤
      ENNReal.ofReal K * ENNReal.ofReal b := by
  refine H.component_four hD hn hK (smooth_connection _ _ _ _) ENNReal.ofReal_ne_top
    (fun t => ?_) fun t => ?_
  · refine (eLpNorm_mono_real fun x => ?_).trans (hc.slices.1 t).2.2.1
    exact spatial_entry_le _ _ j h
  · refine (eLpNorm_mono_real fun x => ?_).trans (hc.slices.1 t).2.2.2.1
    rw [Real.norm_of_nonneg (gradLen_nonneg _ _ _)]
    exact spatial_gradLen_le _ _ j h

theorem Face.temporal_component {α γ : Fin 4} (h : α < γ) :
    H.norm 4 (fun q => connection (D.setting W) 0 q α γ) ≤
      ENNReal.ofReal K * ENNReal.ofReal b := by
  refine H.component_four hD hn hK (smooth_connection _ _ _ _) ENNReal.ofReal_ne_top
    (fun t => ?_) fun t => ?_
  · refine (eLpNorm_mono_real fun x => ?_).trans (hc.slices.1 t).2.2.2.2.2.1
    exact temporal_entry_le _ _ h
  · refine (eLpNorm_mono_real fun x => ?_).trans (hc.slices.1 t).2.2.2.2.2.2.1
    rw [Real.norm_of_nonneg (gradLen_nonneg _ _ _)]
    exact temporal_gradLen_le _ _ h

/-- The fourth norm of the spatial connection matrices on a face, with 18 independent entries. -/
theorem Face.spatial_four : H.norm 4 (spatialLen (D.setting W)) ≤
    ENNReal.ofReal (17/4) * (ENNReal.ofReal K * ENNReal.ofReal b) := by
  have h := H.array_four (u := fun z : Fin 3 × (Fin 4 × Fin 4) =>
      upperEntry (D.setting W) z.1.succ z.2) (fun z => upperEntry_continuous _ _ _)
    (B := ENNReal.ofReal K * ENNReal.ofReal b) (Finset.univ.filter fun z => z.2.1 < z.2.2)
    (fun z hz => ?_) (fun z hz => ?_) (r := 17/4) (by norm_num) ?_
  · refine (le_of_eq (congrArg (H.norm 4) (funext fun q => ?_))).trans h
    rw [spatialLen,spatialConnectionSq,Fintype.sum_prod_type]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => (upperEntry_sum _ _ _).symm)
  · have hz' := (Finset.mem_filter.mp hz).2
    unfold upperEntry
    simp only [if_pos hz']
    exact H.spatial_component hD hn hK hc hz'
  · have hz' : ¬z.2.1 < z.2.2 := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    funext q
    exact if_neg hz'
  · have hs : (Finset.univ.filter fun z : Fin 3 × (Fin 4 × Fin 4) => z.2.1 < z.2.2).card = 18 := by
      decide
    rw [hs]
    norm_num

/-- The fourth norm of the temporal connection matrix on a face, with 6 independent entries. -/
theorem Face.temporal_four : H.norm 4 (temporalLen (D.setting W)) ≤
    ENNReal.ofReal (49/20) * (ENNReal.ofReal K * ENNReal.ofReal b) := by
  have h := H.array_four (u := upperEntry (D.setting W) 0) (fun z => upperEntry_continuous _ _ _)
    (B := ENNReal.ofReal K * ENNReal.ofReal b) (Finset.univ.filter fun z => z.1 < z.2)
    (fun z hz => ?_) (fun z hz => ?_) (r := 49/20) (by norm_num) ?_
  · refine (le_of_eq (congrArg (H.norm 4) (funext fun q => ?_))).trans h
    exact congrArg Real.sqrt (upperEntry_sum _ _ _).symm
  · have hz' := (Finset.mem_filter.mp hz).2
    unfold upperEntry
    simp only [if_pos hz']
    exact H.temporal_component hD hn hK hc hz'
  · have hz' : ¬z.1 < z.2 := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    funext q
    exact if_neg hz'
  · have hs : (Finset.univ.filter fun z : Fin 4 × Fin 4 => z.1 < z.2).card = 6 := by decide
    rw [hs]
    norm_num

end Coefficients

end Curvature.ProductSlab
