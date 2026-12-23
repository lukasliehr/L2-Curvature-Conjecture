import Curvature.Initial.RowHolder
import Curvature.ProductSlab.Atoms.Background
import Curvature.ProductSlab.Atoms.NullForm.Divergence
import Curvature.ProductSlab.Atoms.Weak

/-!
# Limits on almost every leaf

Tools for Theorem `st:improve2B:fixed:potential`. Errors at most `2^{-n}` in `L²` on the n-th
compact cylinder have summable squares, so they converge to zero almost everywhere on the slab and
in `L²` on every cube of almost every leaf. Products of two sequences which converge in `L²`
converge in `L¹`, which gives the limits of the pairings of null forms with bounded tests.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Wave (Point)
open Wave.Normal

section General

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

theorem tendsto_of_square {ι : Type*} {l : Filter ι} {a : ι → ℝ≥0∞}
    (h : Tendsto (fun n => a n ^ 2) l (𝓝 0)) : Tendsto a l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ 2) (ENNReal.pow_pos hε 2)] with n hn
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp hn

/-- A sequence with summable squares in `L²` converges to zero almost everywhere. -/
theorem ae_tendsto_of_squares {f : ℕ → α → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : ∑' n, eLpNorm (f n) 2 μ ^ 2 ≠ ⊤) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have h₁ : ∀ᵐ x ∂μ, ∑' n, ‖f n x‖ₑ ^ 2 < ⊤ :=
    Background.finite_series (fun n => (hf n).enorm.pow_const 2)
      (by simpa only [square_lintegral] using h)
  filter_upwards [h₁] with x hx
  exact tendsto_zero_iff_enorm_tendsto_zero.mpr
    (tendsto_of_square (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne))

/-- The squares of the errors `2^{-n}` are summable, also after a shift. -/
theorem geometric_squares {a : ℕ → ℝ≥0∞} (R : ℕ)
    (h : ∀ n, a n ≤ ENNReal.ofReal ((1 / 2) ^ (n + R))) : ∑' n, a n ^ 2 ≠ ⊤ := by
  refine ne_top_of_le_ne_top summable_geometric_two.tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum fun n => ?_)
  have h₀ : ((1:ℝ) / 2) ^ (n + R) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n R)
  have h₁ : ((1:ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc a n ^ 2 ≤ ENNReal.ofReal ((1 / 2) ^ n) ^ 2 :=
        pow_le_pow_left' ((h n).trans (ENNReal.ofReal_le_ofReal h₀)) 2
    _ = ENNReal.ofReal (((1 / 2) ^ n) ^ 2) := (ENNReal.ofReal_pow (by positivity) 2).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_of_le_one (by positivity) h₁ two_ne_zero)

/-- Fatou's lemma for the norms in `L²` of extended functions. -/
theorem square_liminf {F : ℕ → α → ℝ≥0∞} (hF : ∀ n, AEMeasurable (F n) μ) :
    eLpNorm (fun x => liminf (fun n => F n x) atTop) 2 μ ≤
      liminf (fun n => eLpNorm (F n) 2 μ) atTop := by
  have hs (a : ℕ → ℝ≥0∞) : liminf a atTop ^ 2 = liminf (fun n => a n ^ 2) atTop :=
    Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ 2)
      (fun _ _ h => pow_le_pow_left' h 2) a (ENNReal.continuous_pow 2).continuousAt
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [square_extended,hs]
  simp only [hs,square_extended]
  exact Background.fatou fun n => (hF n).pow_const 2

/-- The products of two sequences which converge in `L²` converge in `L¹`. -/
theorem products_tendsto {X Y : α → ℂ} {x y : ℕ → α → ℂ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hx : ∀ n, AEStronglyMeasurable (x n) μ) (hy : ∀ n, AEStronglyMeasurable (y n) μ)
    (h₁ : Tendsto (fun n => eLpNorm (x n - X) 2 μ) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => eLpNorm (y n - Y) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (x n * y n - X * Y) 1 μ) atTop (𝓝 0) := by
  have hp {f g : α → ℂ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
      eLpNorm (f * g) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ :=
    Initial.RowHolder.extended (by rw [ENNReal.inv_two_add_inv_two,inv_one]) hf hg
      (.of_forall fun p => (norm_mul (f p) (g p)).le)
  have hl : Tendsto (fun n => eLpNorm (x n - X) 2 μ * eLpNorm (y n - Y) 2 μ +
      eLpNorm (x n - X) 2 μ * eLpNorm Y 2 μ + eLpNorm X 2 μ * eLpNorm (y n - Y) 2 μ)
      atTop (𝓝 0) := by
    have a := ENNReal.Tendsto.mul h₁ (.inr ENNReal.zero_ne_top) h₂ (.inr ENNReal.zero_ne_top)
    have b := ENNReal.Tendsto.mul_const h₁ (.inr hY.2.ne)
    have c := ENNReal.Tendsto.const_mul h₂ (.inr hX.2.ne)
    simpa using (a.add b).add c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
    fun n => ?_
  have m₁ := (hx n).sub hX.1
  have m₂ := (hy n).sub hY.1
  have he : x n * y n - X * Y = (x n - X) * (y n - Y) + (x n - X) * Y + X * (y n - Y) := by ring
  change eLpNorm (x n * y n - X * Y) 1 μ ≤ _
  rw [he]
  refine (eLpNorm_add_le ((m₁.mul m₂).add (m₁.mul hY.1)) (hX.1.mul m₂) le_rfl).trans ?_
  exact add_le_add ((eLpNorm_add_le (m₁.mul m₂) (m₁.mul hY.1) le_rfl).trans
    (add_le_add (hp m₁ m₂) (hp m₁ hY.1))) (hp hX.1 m₂)

/-- The pairings of null forms with a bounded test converge if the two gradients converge in
`L²`. -/
theorem pairing_tendsto {X Y : Fin 3 → α → ℂ} {x y : ℕ → Fin 3 → α → ℂ}
    (hX : ∀ m, AEStronglyMeasurable (X m) μ) (hY : ∀ m, AEStronglyMeasurable (Y m) μ)
    (hx : ∀ n m, MemLp (x n m) 2 μ) (hy : ∀ n m, MemLp (y n m) 2 μ)
    (h₁ : ∀ m, Tendsto (fun n => eLpNorm (x n m - X m) 2 μ) atTop (𝓝 0))
    (h₂ : ∀ m, Tendsto (fun n => eLpNorm (y n m - Y m) 2 μ) atTop (𝓝 0)) {v : α → ℂ}
    (hv : AEStronglyMeasurable v μ) {M : ℝ} (hM : ∀ p, ‖v p‖ ≤ M) (i j : Fin 3) :
    Integrable (fun p => nullForm X Y i j p * v p) μ ∧
      Tendsto (fun n => ∫ p, nullForm (x n) (y n) i j p * v p ∂μ) atTop
        (𝓝 (∫ p, nullForm X Y i j p * v p ∂μ)) := by
  have hl {Z : α → ℂ} {z : ℕ → α → ℂ} (hZ : AEStronglyMeasurable Z μ) (hz : ∀ n, MemLp (z n) 2 μ)
      (h : Tendsto (fun n => eLpNorm (z n - Z) 2 μ) atTop (𝓝 0)) : MemLp Z 2 μ := by
    obtain ⟨n,hn⟩ := (ENNReal.tendsto_nhds_zero.mp h 1 one_pos).exists
    have hs : MemLp (z n - Z) 2 μ := ⟨(hz n).1.sub hZ,hn.trans_lt ENNReal.one_lt_top⟩
    simpa only [sub_sub_cancel] using (hz n).sub hs
  have hX' (m) := hl (hX m) (fun n => hx n m) (h₁ m)
  have hY' (m) := hl (hY m) (fun n => hy n m) (h₂ m)
  have hi {f g : Fin 3 → α → ℂ} (hf : ∀ m, MemLp (f m) 2 μ) (hg : ∀ m, MemLp (g m) 2 μ) :
      Integrable (fun p => nullForm f g i j p * v p) μ :=
    (((hf i).integrable_mul (hg j)).sub ((hf j).integrable_mul (hg i))).mul_bdd hv
      (.of_forall hM)
  refine ⟨hi hX' hY',tendsto_integral_of_L1' _ (hi hX' hY').1
    (.of_forall fun n => hi (hx n) (hy n)) ?_⟩
  have a := products_tendsto (hX' i) (hY' j) (fun n => (hx n i).1) (fun n => (hy n j).1)
    (h₁ i) (h₂ j)
  have b := products_tendsto (hX' j) (hY' i) (fun n => (hx n j).1) (fun n => (hy n i).1)
    (h₁ j) (h₂ i)
  have hs : Tendsto (fun n => ENNReal.ofReal M * (eLpNorm (x n i * y n j - X i * Y j) 1 μ +
      eLpNorm (x n j * y n i - X j * Y i) 1 μ)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a.add b) (.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
    fun n => ?_
  have hm {f g : Fin 3 → α → ℂ} (hf : ∀ m, MemLp (f m) 2 μ) (hg : ∀ m, MemLp (g m) 2 μ)
      (i j : Fin 3) : AEStronglyMeasurable (f i * g j) μ := (hf i).1.mul (hg j).1
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := M)
    (g := (x n i * y n j - X i * Y j) - (x n j * y n i - X j * Y i))
    (.of_forall fun p => ?_) 1).trans (mul_le_mul_right (eLpNorm_sub_le
      ((hm (hx n) (hy n) i j).sub (hm hX' hY' i j)) ((hm (hx n) (hy n) j i).sub (hm hX' hY' j i))
        le_rfl) _)
  have he : nullForm (x n) (y n) i j p * v p - nullForm X Y i j p * v p =
      v p * ((x n i p * y n j p - X i p * Y j p) - (x n j p * y n i p - X j p * Y i p)) := by
    simp only [nullForm]
    ring
  change ‖nullForm (x n) (y n) i j p * v p - nullForm X Y i j p * v p‖ ≤ _
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _)

end General

namespace Product

variable {S : ℝ} (P : Product S)

theorem leaf_ac (t : ℝ) : P.μ t ≪ volume := withDensity_absolutelyContinuous _ _

/-- A property almost everywhere on the slab holds almost everywhere on almost every leaf. -/
theorem ae_leaves {Q : Point 3 → Prop} (h : ∀ᵐ p ∂P.vol, Q p) :
    ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ᵐ x ∂P.μ t, Q (t,x) := by
  have h₁ : ∀ᵐ p ∂volume.restrict (strip 0 S), Q p := (P.ac_volumeOn Subset.rfl).ae_le h
  rw [← slab_measure] at h₁
  filter_upwards [Measure.ae_ae_of_ae_prod h₁] with t ht
  exact (P.leaf_ac t).ae_le ht

theorem leaves_measurable {E : Type*} [TopologicalSpace E] [PseudoMetrizableSpace E]
    {f : Point 3 → E} (h : AEStronglyMeasurable f (volume.restrict (strip 0 S))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 S), AEStronglyMeasurable (fun x => f (t,x)) (P.μ t) := by
  rw [← slab_measure] at h
  filter_upwards [h.prodMk_left] with t ht
  exact ht.mono_ac (P.leaf_ac t)

/-- Locally square integrable functions are measurable on the slab. -/
theorem measurable_of_cylinders {f : Point 3 → ℂ}
    (h : ∀ L, MemLp f 2 (P.volumeOn (Impulse.cylinder S L))) :
    AEStronglyMeasurable f (volume.restrict (strip 0 S)) := by
  have hu : strip 0 S = ⋃ n : ℕ, Impulse.cylinder S n := subset_antisymm
    (fun p hp => mem_iUnion.mpr ⟨⌈‖p.2‖⌉₊,mem_cylinder hp (Nat.le_ceil _)⟩)
    (iUnion_subset fun n => cylinder_strip _)
  rw [hu,aestronglyMeasurable_iUnion_iff]
  exact fun n => (h n).1.mono_ac (P.ac_volumeOn (cylinder_strip _))

theorem cube_memLp {t : ℝ} (ht : t ∈ Icc 0 S) {f : Space → ℂ} (hf : Continuous f) (R : ℕ) :
    MemLp f 2 ((P.μ t).restrict (Impulse.cube R)) := by
  haveI := P.slice_locallyFinite ht
  haveI : IsFiniteMeasure ((P.μ t).restrict (Impulse.cube R)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (Impulse.cube_compact R).measure_lt_top⟩
  obtain ⟨C,hC⟩ := (Impulse.cube_compact R).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem (Impulse.cube_measurable R) hC)

/-- Errors at most `2^{-n}` in `L²` on the n-th cylinder converge to zero almost everywhere, and in
`L²` on every cube of almost every leaf. -/
theorem leaf_limits {Λ : ℝ} (hP : P.Regular Λ) {r : ℕ → Point 3 → ℂ}
    (hm : ∀ n, AEStronglyMeasurable (r n) (volume.restrict (strip 0 S)))
    (hr : ∀ n : ℕ, eLpNorm (r n) 2 (P.volumeOn (Impulse.cylinder S n)) ≤
      ENNReal.ofReal ((1 / 2) ^ n)) :
    (∀ᵐ p ∂P.vol, Tendsto (fun n => r n p) atTop (𝓝 0)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ R : ℕ, Tendsto (fun n =>
        eLpNorm (fun x => r n (t,x)) 2 ((P.μ t).restrict (Impulse.cube R))) atTop (𝓝 0) := by
  have hc (R n : ℕ) : eLpNorm (r (n + R)) 2 (P.volumeOn (Impulse.cylinder S R)) ≤
      ENNReal.ofReal ((1 / 2) ^ (n + R)) :=
    (eLpNorm_mono_measure _ (P.volumeOn_mono (cylinder_mono
      (by exact_mod_cast Nat.le_add_left R n)))).trans (hr _)
  have hv (n R : ℕ) : AEStronglyMeasurable (r n) (P.volumeOn (Impulse.cylinder S R)) :=
    ((hm n).mono_measure (Measure.restrict_mono (cylinder_strip _) le_rfl)).mono_ac
      (P.volumeOn_ac _)
  constructor
  · refine P.ae_vol fun R => ?_
    filter_upwards [ae_tendsto_of_squares (fun n => hv (n + R) R) (geometric_squares R (hc R))]
      with p hp
    exact (tendsto_add_atTop_iff_nat R).mp hp
  refine ae_all_iff.mpr fun R => ?_
  let f (n : ℕ) : Point 3 → ℂ := (Impulse.cylinder S R).indicator (r (n + R))
  have hf (n : ℕ) : AEStronglyMeasurable (f n) (volume.restrict (strip 0 S)) :=
    (hm _).indicator (Impulse.cylinder_measurable S R)
  have h₃ (n : ℕ) : ∫⁻ t in Icc 0 S, P.sliceNorm 2 (fun p => ‖f n p‖) t ^ 2 ≤
      ENNReal.ofReal √2 ^ 2 * eLpNorm (r (n + R)) 2 (P.volumeOn (Impulse.cylinder S R)) ^ 2 := by
    refine (square_extended _ _).symm.trans_le ?_
    rw [← mul_pow]
    refine pow_le_pow_left' ((P.mixed_square hP (hf n).norm).trans (le_of_eq ?_)) 2
    rw [eLpNorm_norm,eLpNorm_indicator_eq_eLpNorm_restrict (Impulse.cylinder_measurable S R),
      P.volumeOn_restrict (cylinder_strip _)]
  have hs : ∀ᵐ t ∂volume.restrict (Icc 0 S),
      ∑' n, P.sliceNorm 2 (fun p => ‖f n p‖) t ^ 2 < ⊤ := by
    refine Background.finite_series (fun n => (P.sliceNorm_measurable (hf n).norm two_ne_zero
      ENNReal.ofNat_ne_top).pow_const 2) (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h₃))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (geometric_squares R (hc R))
  filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with t ht hI
  refine (tendsto_add_atTop_iff_nat R).mp ((tendsto_of_square
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne)).congr fun n => ?_)
  rw [sliceNorm,eLpNorm_norm (fun x => f n (t,x)),
    ← eLpNorm_indicator_eq_eLpNorm_restrict (Impulse.cube_measurable R)]
  refine congrArg (eLpNorm · 2 (P.μ t)) (funext fun x => ?_)
  by_cases hx : x ∈ Impulse.cube R
  · rw [indicator_of_mem hx]
    exact indicator_of_mem (show ((t,x) : Point 3) ∈ Impulse.cylinder S R from ⟨hI,hx⟩) _
  · rw [indicator_of_notMem hx]
    exact indicator_of_notMem (fun h => hx h.2) _

end Product

end Curvature.ProductSlab.FixedPhase
