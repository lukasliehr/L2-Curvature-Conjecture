import Curvature.Recovery.Order.SpatialRows
import Curvature.Recovery.Order.TemporalLists

/-!
# The lowest gradient of the temporal connection

Lemma `st:fd175-1:A0-source`. The products of the source are bounded by Hölder's inequality in
`L^(6/5)` and `L^(3/2)` with factors in the low norms (LB1), and the scalar gradient input gives
`‖dA₀‖_{2∩3} ≤ C η²`. The constant is chosen after `C_low` and `C_sc` only. So the estimates are
made uniformly over the leaves of all data with these two constants.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Leafwise (Regular size)
open Optical.FixedFace (Dominated)

set_option linter.checkUnivs false in
/-- The leaves of all data with given constants `C_low` and `C_sc`. -/
structure BaseLeaf (c c' : ℝ) where
  {Λ : SpatialConstants}
  {m : ℕ}
  x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m
  low : Λ.low = c
  scalar : Λ.scalar = c'

namespace BaseLeaf

variable {c c' : ℝ} {κ κ' : Type*} [Fintype κ] [Fintype κ'] {p : ℝ≥0∞}
  {U : ∀ z : BaseLeaf.{u₁,u₂,u₃,u₄} c c', z.x.M → κ → ℝ}
  {V : ∀ z : BaseLeaf.{u₁,u₂,u₃,u₄} c c', z.x.M → κ' → ℝ}
  {G : BaseLeaf.{u₁,u₂,u₃,u₄} c c' → ℝ≥0∞}

/-- The length of an array at the points of the leaves. -/
def length (U : ∀ z : BaseLeaf c c', z.x.M → κ → ℝ) (w : Σ z : BaseLeaf c c', z.x.leaf) : ℝ≥0∞ :=
  ‖arrayNorm (U w.1 (w.1.x.map w.2))‖ₑ

/-- The norms of an array on the leaves. -/
def norms (p : ℝ≥0∞) (U : ∀ z : BaseLeaf c c', z.x.M → κ → ℝ) : BaseLeaf c c' → ℝ≥0∞ :=
  size (fun z : BaseLeaf c c' => z.x.measure) p (length U)

theorem norms_eq (p : ℝ≥0∞) (U : ∀ z : BaseLeaf c c', z.x.M → κ → ℝ) :
    norms p U = fun z => z.x.norm p (U z) :=
  funext fun z => eLpNorm_enorm (μ := z.x.measure) fun y => arrayNorm (U z (z.x.map y))

theorem length_regular (hU : ∀ z, SmoothArray z.x.I (U z)) : Regular (length U) := fun z =>
  (level_measurable z.x.level.smooth.continuous (hU z)).enorm

theorem low_row {f : BaseLeaf.{u₁,u₂,u₃,u₄} c c' → ℝ≥0∞}
    (h : ∀ z : BaseLeaf c c', f z ≤ ENNReal.ofReal (z.Λ.low * z.x.η)) :
    f ≲ fun z => ENNReal.ofReal z.x.η :=
  .of_real c fun z => (h z).trans_eq (by
    rw [ENNReal.ofReal_mul (zero_le_one.trans z.Λ.one_le_low),z.low])

theorem joined_row (hU : ∀ z, SmoothArray z.x.I (U z)) (hV : ∀ z, SmoothArray z.x.I (V z))
    (hp : 1 ≤ p) (h₁ : norms p U ≲ G) (h₂ : norms p V ≲ G) :
    norms p (fun z => joined (U z) (V z)) ≲ G := by
  refine .le_of (Leafwise.size_le (g := fun w => length U w + length V w) (fun w => ?_) p)
    (Leafwise.size_add hp (length_regular hU) (length_regular hV) h₁ h₂)
  have h₁ := arrayNorm_nonneg (U w.1 (w.1.x.map w.2))
  have h₂ := arrayNorm_nonneg (V w.1 (w.1.x.map w.2))
  rw [length,length,length,Real.enorm_of_nonneg (arrayNorm_nonneg _),Real.enorm_of_nonneg h₁,
    Real.enorm_of_nonneg h₂,← ENNReal.ofReal_add h₁ h₂]
  exact ENNReal.ofReal_le_ofReal (joined_length _ _ _)

/-- `W = (A,a)` -/
def W (z : BaseLeaf c c') := joined z.x.A z.x.a
/-- `(𝐑,dA,dA₀)` -/
def Y (z : BaseLeaf c c') := joined z.x.R (joined (grad z.x.C z.x.A) (grad z.x.C z.x.A₀))
/-- `𝒜` -/
def full (z : BaseLeaf c c') := connectionField z.x.C

theorem smooth_W (z : BaseLeaf c c') : SmoothArray z.x.I (W z) := z.x.smooth_A.joined z.x.smooth_a
theorem smooth_Y (z : BaseLeaf c c') : SmoothArray z.x.I (Y z) :=
  z.x.smooth_R.joined (z.x.smooth_A.grad.joined z.x.smooth_A₀.grad)
theorem smooth_full (z : BaseLeaf c c') : SmoothArray z.x.I (full z) :=
  fun a => z.x.C.smooth_A a.1 a.2.1 a.2.2

theorem W_row (hp : p ∈ [(3:ℝ≥0∞),6]) :
    norms p (W (c := c) (c' := c')) ≲ fun z => ENNReal.ofReal z.x.η := by
  have hA {r : ℝ≥0∞} (hr : r ∈ [(2:ℝ≥0∞),6]) : norms r (fun z : BaseLeaf c c' => z.x.A) ≲
      fun z => ENNReal.ofReal z.x.η := by
    rw [norms_eq]
    exact low_row fun z => z.x.A_le hr
  have ha : norms p (fun z : BaseLeaf c c' => z.x.a) ≲ fun z => ENNReal.ofReal z.x.η := by
    rw [norms_eq]
    exact low_row fun z => z.x.a_le hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact joined_row (fun z => z.x.smooth_A) (fun z => z.x.smooth_a) (by norm_num)
      (Leafwise.size_three (length_regular fun z => z.x.smooth_A) (hA (by simp)) (hA (by simp))) ha
  · exact joined_row (fun z => z.x.smooth_A) (fun z => z.x.smooth_a) (by norm_num)
      (hA (by simp)) ha

theorem Y_row : norms 2 (Y (c := c) (c' := c')) ≲ fun z => ENNReal.ofReal z.x.η := by
  refine joined_row (fun z => z.x.smooth_R)
    (fun z => z.x.smooth_A.grad.joined z.x.smooth_A₀.grad) (by norm_num) ?_
    (joined_row (fun z => z.x.smooth_A.grad) (fun z => z.x.smooth_A₀.grad) (by norm_num) ?_ ?_)
  · rw [norms_eq]
    exact low_row fun z => (z.x.jets_zero 2 z.x.R).symm.trans_le
      ((z.x.summands 0).1.trans z.x.datum.fields)
  · rw [norms_eq]
    exact low_row fun z => (z.x.jets_one 2 z.x.A).symm.trans_le
      ((z.x.summands 0).2.1.trans z.x.datum.fields)
  · rw [norms_eq]
    exact low_row fun z => (z.x.jets_one 2 z.x.A₀).symm.trans_le (z.x.gradient_le (by simp))

theorem full_row (hp : p ∈ [(4:ℝ≥0∞),6]) :
    norms p (full (c := c) (c' := c')) ≲ fun z => ENNReal.ofReal z.x.η := by
  rw [norms_eq]
  exact low_row fun z => z.x.connection_le hp

theorem length_eq (U : ∀ z : BaseLeaf c c', z.x.M → κ → ℝ) (w : Σ z : BaseLeaf c c', z.x.leaf) :
    length U w = ENNReal.ofReal (arrayNorm (U w.1 (w.1.x.map w.2))) :=
  Real.enorm_of_nonneg (arrayNorm_nonneg _)

/-- The products of the source in terms of the fields on the slab. -/
theorem products_value {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Setting I g t) (p : M) :
    TemporalSource.Values.products (TemporalSource.valuesAt C p) =
      joined (tensorField (joined (spatialField C) (accelerationField C))
          (joined (curvatureField C) (joined (grad C (spatialField C)) (grad C (temporalField C)))))
        (tensorField (joined (spatialField C) (accelerationField C))
          (tensorField (connectionField C) (connectionField C))) p := by
  have hW : TemporalSource.Values.W (TemporalSource.valuesAt C p) =
      joined (spatialField C) (accelerationField C) p := by
    funext b
    cases b with
    | inl b => rfl
    | inr i => exact (C.temporal_boost i _).1
  funext a
  cases a with
  | inl a => exact congrArg (· * _) (congrFun hW a.1)
  | inr a => exact congrArg (· * _) (congrFun hW a.1)

/-- The pointwise bound of the source. -/
theorem source_length : length (fun z : BaseLeaf.{u₁,u₂,u₃,u₄} c c' => lapField z.x.C z.x.A₀) ≲
    fun w => length W w * length Y w + length W w * (length full w * length full w) := by
  obtain ⟨Φ,hΦ⟩ := TemporalSource.source_class.{u₁,u₂,u₃}
  refine .of_real (linearBound Φ) fun w => ?_
  obtain ⟨z,y⟩ := w
  simp only [length_eq]
  have hw := arrayNorm_nonneg (W z (z.x.map y))
  have hy := arrayNorm_nonneg (Y z (z.x.map y))
  have hf := arrayNorm_nonneg (full z (z.x.map y))
  rw [← ENNReal.ofReal_mul hw,← ENNReal.ofReal_mul hf,← ENNReal.ofReal_mul hw,
    ← ENNReal.ofReal_add (mul_nonneg hw hy) (mul_nonneg hw (mul_nonneg hf hf)),
    ← ENNReal.ofReal_mul (linearBound_nonneg Φ)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : lapField z.x.C z.x.A₀ (z.x.map y) =
      Φ (TemporalSource.Values.products (TemporalSource.valuesAt z.x.C (z.x.map y))) :=
    hΦ z.x.C z.x.h.vacuum z.x.h.coulomb _
  rw [he,products_value]
  refine (linearBound_le Φ _).trans (mul_le_mul_of_nonneg_left ?_ (linearBound_nonneg Φ))
  refine (joined_length _ _ _).trans_eq ?_
  rw [tensor_length,tensor_length,tensor_length]
  rfl

theorem base_row : (fun z : BaseLeaf.{u₁,u₂,u₃,u₄} c c' =>
    z.x.jets 2 1 z.x.A₀ + z.x.jets 3 1 z.x.A₀) ≲ fun z => ENNReal.ofReal (z.x.η ^ 2) := by
  let N (z : BaseLeaf.{u₁,u₂,u₃,u₄} c c') : ℝ≥0∞ := ENNReal.ofReal z.x.η
  have hW₃ : norms 3 W ≲ N := W_row (by simp)
  have hW₆ : norms 6 W ≲ N := W_row (by simp)
  have hf₄ : norms 4 full ≲ N := full_row (by simp)
  have hf₆ : norms 6 full ≲ N := full_row (by simp)
  have rW := length_regular (smooth_W (c := c) (c' := c'))
  have rY := length_regular (smooth_Y (c := c) (c' := c'))
  have rf := length_regular (smooth_full (c := c) (c' := c'))
  have hq : (fun z => N z * N z) ≲ fun z => ENNReal.ofReal (z.x.η ^ 2) := .of_le fun z => by
    rw [sq,ENNReal.ofReal_mul z.x.datum.positive.le]
  have hc : (fun z => N z * (N z * N z)) ≲ fun z => ENNReal.ofReal (z.x.η ^ 2) :=
    .le_of (fun z => (mul_le_mul_left (ENNReal.ofReal_le_one.mpr z.x.datum.small) _).trans_eq
      (one_mul _)) hq
  have hs {r : ℝ≥0∞} (hr : 1 ≤ r) {F F' : BaseLeaf.{u₁,u₂,u₃,u₄} c c' → ℝ≥0∞}
      (h₁ : size (fun z : BaseLeaf c c' => z.x.measure) r (fun w => length W w * length Y w) ≲ F)
      (h₂ : size (fun z : BaseLeaf c c' => z.x.measure) r
        (fun w => length W w * (length full w * length full w)) ≲ F')
      (h₃ : F ≲ fun z => ENNReal.ofReal (z.x.η ^ 2))
      (h₄ : F' ≲ fun z => ENNReal.ofReal (z.x.η ^ 2)) :
      (fun z : BaseLeaf c c' => z.x.norm r (lapField z.x.C z.x.A₀)) ≲
        fun z => ENNReal.ofReal (z.x.η ^ 2) := by
    rw [← norms_eq]
    exact (Leafwise.size_mono ((rW.mul rY).add (rW.mul (rf.mul rf))) source_length r).trans
      (Leafwise.size_add hr (rW.mul rY) (rW.mul (rf.mul rf)) (h₁.trans h₃) (h₂.trans h₄))
  have hn : (6/5 : ℝ≥0∞) ≠ 0 ∧ (3/2 : ℝ≥0∞) ≠ 0 := by simp
  have hr {a b : ℝ≥0∞} (hb : b ≠ 0) (hb' : b ≠ ⊤) (h : b ≤ a) : 1 ≤ a / b := by
    rwa [ENNReal.le_div_iff_mul_le (.inl hb) (.inl hb'),one_mul]
  have h₁ := hs (r := 6/5) (hr (by norm_num) (by norm_num) (by norm_num))
    (Leafwise.size_mul (p := 3) (q := 2) (Leafwise.exponent_two (by norm_num) (by norm_num) hn.1
      (by norm_num [ENNReal.toReal_div])) rW rY hW₃ Y_row)
    (Leafwise.size_mul (p := 3) (q := 2) (Leafwise.exponent_two (by norm_num) (by norm_num) hn.1
      (by norm_num [ENNReal.toReal_div])) rW (rf.mul rf) hW₃
      (Leafwise.size_mul (p := 4) (q := 4) (Leafwise.exponent_two (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) rf rf hf₄ hf₄)) hq hc
  have h₂ := hs (r := 3/2) (hr (by norm_num) (by norm_num) (by norm_num))
    (Leafwise.size_mul (p := 6) (q := 2) (Leafwise.exponent_two (by norm_num) (by norm_num) hn.2
      (by norm_num [ENNReal.toReal_div])) rW rY hW₆ Y_row)
    (Leafwise.size_mul (p := 3) (q := 3) (Leafwise.exponent_two (by norm_num) (by norm_num) hn.2
      (by norm_num [ENNReal.toReal_div])) rW (rf.mul rf) hW₃
      (Leafwise.size_mul (p := 6) (q := 6) (Leafwise.exponent_two (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) rf rf hf₆ hf₆)) hq hc
  refine .le_of (fun z => ?_) (((h₁.add h₂).scale c').natCast_mul
    (Fintype.card (Unit × Fin 4 × Fin 4)))
  have hl := level_gradient z.x.C z.x.level z.x.smooth_A₀ z.x.inputs
    ((z.x.A₀_le (by simp)).trans_lt ENNReal.ofReal_lt_top)
    ((z.x.jets_one 2 z.x.A₀).symm.trans_lt ((z.x.gradient_le (by simp)).trans_lt
      ENNReal.ofReal_lt_top)) (h₁.lt_top ENNReal.ofReal_lt_top) (h₂.lt_top ENNReal.ofReal_lt_top)
  rw [z.scalar] at hl
  exact (congrArg₂ (· + ·) (z.x.jets_one 2 z.x.A₀) (z.x.jets_one 3 z.x.A₀)).trans_le hl

end BaseLeaf

/-- **Lemma** `st:fd175-1:A0-source`. The contractions for `ΔA₀ ∈ W (𝐑,dA,dA₀) + W 𝒜²` with
`W = (A,a)` and `𝒜 = (A₀,A)` are one linear map. The constant `C_base` depends only on `C_low` and
`C_sc`, in particular not on the order and the other constants of the datum. -/
theorem temporal_source (c c' : ℝ) :
    (∃ Φ : (_ → ℝ) →ₗ[ℝ] Unit × Fin 4 × Fin 4 → ℝ,
      ∀ {Λ : SpatialConstants} {m : ℕ} (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.J)
        (x : D.P s), lapField D.C (temporalField D.C) (D.j s x) =
          Φ (joined
            (tensorField (joined (spatialField D.C) (accelerationField D.C))
              (joined (curvatureField D.C)
                (joined (grad D.C (spatialField D.C)) (grad D.C (temporalField D.C)))))
            (tensorField (joined (spatialField D.C) (accelerationField D.C))
              (tensorField (connectionField D.C) (connectionField D.C))) (D.j s x))) ∧
    ∃ b : ℝ, 1 ≤ b ∧ ∀ {Λ : SpatialConstants} {m : ℕ} (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m)
      (s : D.K.interval), Λ.low = c → Λ.scalar = c' →
        (D.h.over D.K).meet (grad D.C (temporalField D.C)) [2,3] s ≤
          ENNReal.ofReal (b * D.η ^ 2) := by
  refine ⟨?_,?_⟩
  · obtain ⟨Φ,hΦ⟩ := TemporalSource.source_class.{u₁,u₂,u₃}
    refine ⟨Φ,fun D s x => ?_⟩
    rw [← BaseLeaf.products_value]
    exact hΦ D.C D.h.vacuum D.h.coulomb _
  · obtain ⟨b,hb,h⟩ := (BaseLeaf.base_row.{u₁,u₂,u₃,u₄} (c := c) (c' := c')).bound
    refine ⟨b,hb,fun {Λ m} D s hl hs => ?_⟩
    rw [ENNReal.ofReal_mul (zero_le_one.trans hb)]
    refine le_trans (le_of_eq ?_) (h ⟨⟨D,s⟩,hl,hs⟩)
    rw [SpatialLeaf.jets_one,SpatialLeaf.jets_one]
    exact congrArg (_ + ·) (add_zero _)

end Curvature.Recovery
