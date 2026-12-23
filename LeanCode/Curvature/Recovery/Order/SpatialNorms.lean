import Curvature.Analysis.Elementary.Calculus
import Curvature.Recovery.Order.SpatialColumns

/-!
# Available spatial and adjacent norms

Lemma `st:fd175-1:spatial-norms`. The table is a structure on one leaf of a datum with one constant
for all entries, and this constant depends only on the parameters of the datum. An entry `i` of the
table is the bound `c Q_i`, and all `Q_i` are finite. At the highest order the interpolation is done
before the lower index is enlarged, which gives the adjacent estimate and with Young's inequality
the absorption of `η U`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Setting)
open Harmonic (X)
open Optical.FixedFace (Dominated)

/-! ### The statement -/

section Statement

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (K : ClosedCut J) (B : Cartan.Potential I M) (η : ℝ) (m : ℕ)
  {κ : Type*} [Fintype κ]

/-- `X = ‖d^(m+1) A‖₂` -/
def FramedSlab.topX (s : K.interval) : ℝ≥0∞ :=
  (h.over K).slice 2 (jet C (m + 1) (spatialField C)) s

/-- `Y = ‖d^m 𝐑‖₂` -/
def FramedSlab.topY (s : K.interval) : ℝ≥0∞ := (h.over K).slice 2 (jet C m (curvatureField C)) s

/-- `Z = ‖d^(m+2) B‖₂` -/
def FramedSlab.topZ (s : K.interval) : ℝ≥0∞ := (h.over K).slice 2 (jet C (m + 2) (matrices B.B)) s

/-- `U = ‖d^m A‖₃ + ‖d^(m-1) 𝐑‖₃ + ‖d^(m+1) B‖₃` -/
def FramedSlab.topU (s : K.interval) : ℝ≥0∞ :=
  (h.over K).slice 3 (jet C m (spatialField C)) s +
    (h.over K).slice 3 (jet C (m - 1) (curvatureField C)) s +
    (h.over K).slice 3 (jet C (m + 1) (matrices B.B)) s

/-- The rows with the entries `j⁻,j,j`, for the array `d^(j+n) V`. -/
def LowerRow (c : ℝ) (s : K.interval) (n : ℕ) (V : M → κ → ℝ) : Prop := ∀ i ≤ m,
  (h.over K).slice 2 (jet C (i + n) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m (i - 1) ∧
  (h.over K).slice 3 (jet C (i + n) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m i ∧
  (h.over K).slice 6 (jet C (i + n) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m i

/-- The rows with the entries `j,j+1,j+1`, for the array `d^(j+n) V`. -/
def UpperRow (c : ℝ) (s : K.interval) (n : ℕ) (V : M → κ → ℝ) : Prop := ∀ i ≤ m,
  (h.over K).slice 2 (jet C (i + n) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m i ∧
  (i < m →
    (h.over K).slice 3 (jet C (i + n) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m (i + 1) ∧
    (h.over K).slice 6 (jet C (i + n) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m (i + 1))

/-- The row with the entries `j,j,j+1` for `d^(j+1) V` and `j < m`. -/
def TemporalRow (c : ℝ) (s : K.interval) (V : M → κ → ℝ) : Prop := ∀ i < m,
  (h.over K).slice 2 (jet C (i + 1) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m i ∧
  (h.over K).slice 3 (jet C (i + 1) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m i ∧
  (i + 1 < m →
    (h.over K).slice 6 (jet C (i + 1) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m (i + 1))

/-- The table of `st:fd175-1:spatial-norms` on the leaf at `s` with the constant `c`, together with
the low norms, the projections of the connection and the bounds at the highest order. -/
structure SpatialTable (c : ℝ) (s : K.interval) : Prop where
  finite : ∀ i, h.sizeQ K B η m i < ⊤
  connection : LowerRow h K B η m c s 0 (spatialField C)
  potential : LowerRow h K B η m c s 1 (matrices B.B)
  curvature : UpperRow h K B η m c s 0 (curvatureField C)
  error : UpperRow h K B η m c s 1 (curlError C B.B)
  velocity : ∀ i, 1 ≤ i → i ≤ m →
    (h.over K).slice 2 (jet C i (time C (matrices B.B))) s ≤
      ENNReal.ofReal c * h.sizeQ K B η m (i - 1) ∧
    (h.over K).slice 3 (jet C i (time C (matrices B.B))) s ≤
      ENNReal.ofReal c * h.sizeQ K B η m i ∧
    (h.over K).slice 6 (jet C i (time C (matrices B.B))) s ≤ ENNReal.ofReal c * h.sizeQ K B η m i
  bottom : (h.over K).slice 6 (temporalField C) s ≤ ENNReal.ofReal c * h.sizeQ K B η m 0 ∧
    (h.over K).slice 6 (time C (matrices B.B)) s ≤ ENNReal.ofReal c * h.sizeQ K B η m 0
  temporal : TemporalRow h K B η m c s (temporalField C)
  low : (h.over K).slice 4 (temporalField C) s ≤ ENNReal.ofReal c * ENNReal.ofReal η ∧
    ∀ p ∈ [(3:ℝ≥0∞),6,⊤],
      (h.over K).slice p (accelerationField C) s ≤ ENNReal.ofReal c * ENNReal.ofReal η
  second : LowerRow h K B η m c s 0 (secondField C)
  acceleration : TemporalRow h K B η m c s (accelerationField C)
  rotation : TemporalRow h K B η m c s (rotationField C)
  /-- the adjacent bounds with `D_(m-1)` -/
  adjacent :
    (h.over K).slice 3 (jet C m (spatialField C)) s ≤
      ENNReal.ofReal c * (h.sizeD K η (m - 1) ^ (1/2:ℝ) * h.topX K m s ^ (1/2:ℝ)) ∧
    (h.over K).slice 3 (jet C (m - 1) (curvatureField C)) s ≤
      ENNReal.ofReal c * (h.sizeD K η (m - 1) ^ (1/2:ℝ) * h.topY K m s ^ (1/2:ℝ)) ∧
    (h.over K).slice 3 (jet C (m + 1) (matrices B.B)) s ≤
      ENNReal.ofReal c * (h.sizeD K η (m - 1) ^ (1/2:ℝ) * h.topZ K B m s ^ (1/2:ℝ))
  total : h.topU K B m s + h.topX K m s + h.topY K m s + h.topZ K B m s ≤
    ENNReal.ofReal c * (h.sizeN K B m + h.sizeD K η m)

end Statement

/-! ### Common constants -/

/-- A uniform bound holds with every large constant. -/
theorem eventually_bound {ι : Type*} {f f' : ι → ℝ≥0∞} (h : f ≲ f') :
    ∀ᶠ c : ℝ in atTop, ∀ i, f i ≤ ENNReal.ofReal c * f' i := by
  obtain ⟨c,-,hc⟩ := h.bound
  filter_upwards [eventually_ge_atTop c] with c' hc' i
  exact (hc i).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc') _)

/-- Young's inequality with values in `[0,∞]`. -/
theorem extended_young {η δ c : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ) (hc : 0 ≤ c) {d v : ℝ≥0∞}
    (hd : d ≠ ⊤) (hv : v ≠ ⊤) :
    ENNReal.ofReal η * (ENNReal.ofReal c * (d ^ (1/2:ℝ) * v ^ (1/2:ℝ))) ≤
      ENNReal.ofReal δ * v + ENNReal.ofReal (c ^ 2 / (4 * δ)) * (ENNReal.ofReal (η ^ 2) * d) := by
  have ha := ENNReal.toReal_nonneg (a := d)
  have hb := ENNReal.toReal_nonneg (a := v)
  rw [← ENNReal.ofReal_toReal hd,← ENNReal.ofReal_toReal hv]
  generalize d.toReal = a at *
  generalize v.toReal = b at *
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),ENNReal.ofReal_rpow_of_nonneg hb (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha _),← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul hη,
    ← ENNReal.ofReal_mul hδ.le,← ENNReal.ofReal_mul (sq_nonneg η),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs {r : ℝ} (hr : 0 ≤ r) : (r ^ (1/2:ℝ)) ^ 2 = r := by
    rw [← Real.sqrt_eq_rpow,Real.sq_sqrt hr]
  have h := quadratic_young (b ^ (1/2:ℝ)) (η * a ^ (1/2:ℝ)) c hδ
  rw [mul_pow,hs ha,hs hb] at h
  calc η * (c * (a ^ (1/2:ℝ) * b ^ (1/2:ℝ))) = c * b ^ (1/2:ℝ) * (η * a ^ (1/2:ℝ)) := by ring
    _ ≤ _ := h
    _ = _ := by ring

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ} {κ : Type*} [Fintype κ]

section Rows

variable {n : ℕ} {V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}

theorem lower_eventually
    (h₂ : ∀ i ≤ m, (fun x : SpatialLeaf Λ m => x.jets 2 (i + n) (V x)) ≲ fun x => x.Q (i - 1))
    (h₃ : ∀ i ≤ m, (fun x : SpatialLeaf Λ m => x.jets 3 (i + n) (V x)) ≲ fun x => x.Q i)
    (h₆ : ∀ i ≤ m, (fun x : SpatialLeaf Λ m => x.jets 6 (i + n) (V x)) ≲ fun x => x.Q i) :
    ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf Λ m, LowerRow x.h x.K x.B x.η m c x.s n (V x) := by
  have h := (Set.finite_Iic m).eventually_all.mpr fun i hi =>
    (eventually_bound (h₂ i hi)).and ((eventually_bound (h₃ i hi)).and (eventually_bound (h₆ i hi)))
  filter_upwards [h] with c hc x i hi
  exact ⟨(hc i hi).1 x,(hc i hi).2.1 x,(hc i hi).2.2 x⟩

theorem upper_eventually
    (h₂ : ∀ i ≤ m, (fun x : SpatialLeaf Λ m => x.jets 2 (i + n) (V x)) ≲ fun x => x.Q i)
    (h₃ : ∀ i < m, (fun x : SpatialLeaf Λ m => x.jets 3 (i + n) (V x)) ≲ fun x => x.Q (i + 1))
    (h₆ : ∀ i < m, (fun x : SpatialLeaf Λ m => x.jets 6 (i + n) (V x)) ≲ fun x => x.Q (i + 1)) :
    ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf Λ m, UpperRow x.h x.K x.B x.η m c x.s n (V x) := by
  have h := (Set.finite_Iic m).eventually_all.mpr fun i hi => eventually_bound (h₂ i hi)
  have h' := (Set.finite_Iio m).eventually_all.mpr fun i hi =>
    (eventually_bound (h₃ i hi)).and (eventually_bound (h₆ i hi))
  filter_upwards [h,h'] with c hc hc' x i hi
  exact ⟨hc i hi x,fun hi' => ⟨(hc' i hi').1 x,(hc' i hi').2 x⟩⟩

theorem temporal_eventually
    (h₂ : ∀ i < m, (fun x : SpatialLeaf Λ m => x.jets 2 (i + 1) (V x)) ≲ fun x => x.Q i)
    (h₃ : ∀ i < m, (fun x : SpatialLeaf Λ m => x.jets 3 (i + 1) (V x)) ≲ fun x => x.Q i)
    (h₆ : ∀ i < m, (fun x : SpatialLeaf Λ m => x.jets 6 i (V x)) ≲ fun x => x.Q i) :
    ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf Λ m, TemporalRow x.h x.K x.B x.η m c x.s (V x) := by
  have h := (Set.finite_Iio m).eventually_all.mpr fun i hi =>
    (eventually_bound (h₂ i hi)).and ((eventually_bound (h₃ i hi)).and (eventually_bound (h₆ i hi)))
  filter_upwards [h] with c hc x i hi
  exact ⟨(hc i hi).1 x,(hc i hi).2.1 x,fun hi' => (hc (i + 1) hi').2.2 x⟩

end Rows

/-! ### The highest order -/

section Top

/-- Interpolation before the lower index `m-1` is enlarged. -/
theorem adjacent_row (hm : 1 ≤ m) {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
    (hU : ∀ x, SmoothArray x.I (U x)) {j : ℕ}
    (h₀ : (fun x : SpatialLeaf Λ m => x.jets 2 j (U x)) ≲ fun x => x.Q (m - 1))
    (h₁ : (fun x : SpatialLeaf Λ m => x.jets 2 (j + 1) (U x)) ≲ fun x => x.Q m) :
    (fun x : SpatialLeaf Λ m => x.jets 3 j (U x)) ≲ fun x =>
      x.h.sizeD x.K x.η (m - 1) ^ (1/2:ℝ) * x.jets 2 (j + 1) (U x) ^ (1/2:ℝ) :=
  .le_of (three_le hU) (((h₀.rpow (by norm_num)).mul ((six_le hU (finite_row h₀)
    (finite_row h₁)).rpow (by norm_num))).le_right fun x => by
      rw [x.Q_of_lt (Nat.sub_lt hm Nat.one_pos)])

theorem adjacent_A (hm : 1 ≤ m) : (fun x : SpatialLeaf Λ m => x.jets 3 m x.A) ≲ fun x =>
    x.h.sizeD x.K x.η (m - 1) ^ (1/2:ℝ) * x.jets 2 (m + 1) x.A ^ (1/2:ℝ) :=
  adjacent_row hm (fun x => x.smooth_A) (A_two' le_rfl) (A_two le_rfl)

theorem adjacent_R (hm : 1 ≤ m) : (fun x : SpatialLeaf Λ m => x.jets 3 (m - 1) x.R) ≲ fun x =>
    x.h.sizeD x.K x.η (m - 1) ^ (1/2:ℝ) * x.jets 2 m x.R ^ (1/2:ℝ) := by
  have he := Nat.sub_add_cancel hm
  have h := adjacent_row (Λ := Λ) hm (U := fun x => x.R) (j := m - 1) (fun x => x.smooth_R)
    (R_two (Nat.sub_le _ _)) (by rw [he]; exact R_two le_rfl)
  rwa [he] at h

theorem adjacent_B (hm : 1 ≤ m) : (fun x : SpatialLeaf Λ m => x.jets 3 (m + 1) x.B') ≲ fun x =>
    x.h.sizeD x.K x.η (m - 1) ^ (1/2:ℝ) * x.jets 2 (m + 2) x.B' ^ (1/2:ℝ) :=
  adjacent_row hm (fun x => x.smooth_B') (B_two' le_rfl) (B_two le_rfl)

theorem R_adjacent (hm : 1 ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 3 (m - 1) x.R) ≲ fun x => x.Q m := by
  have h := R_three (Λ := Λ) (Nat.sub_lt hm Nat.one_pos)
  rwa [Nat.sub_add_cancel hm] at h

theorem U_row (hm : 1 ≤ m) :
    (fun x : SpatialLeaf Λ m => x.h.topU x.K x.B m x.s) ≲ fun x => x.Q m :=
  ((A_three le_rfl).add (R_adjacent hm)).add (B_three le_rfl)

/-- The absorption of one adjacent norm. -/
theorem absorb_row (hm : 1 ≤ m) {f v : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
    (hf : f ≲ fun x => x.h.sizeD x.K x.η (m - 1) ^ (1/2:ℝ) * v x ^ (1/2:ℝ))
    (hv : v ≲ fun x => x.Q m) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf Λ m,
      ENNReal.ofReal x.η * f x ≤
        ENNReal.ofReal δ * v x + ENNReal.ofReal c * x.h.sizeD x.K x.η m := by
  obtain ⟨c,hc₁,hc⟩ := hf.bound
  filter_upwards [eventually_ge_atTop (c ^ 2 / (4 * δ))] with c' hc' x
  have hd : x.h.sizeD x.K x.η (m - 1) ≠ ⊤ := by
    rw [← x.Q_of_lt (Nat.sub_lt hm Nat.one_pos)]
    exact (x.Q_lt_top _).ne
  refine (mul_le_mul_right (hc x) _).trans ((extended_young x.datum.positive.le hδ
    (zero_le_one.trans hc₁) hd (finite_row hv x).ne).trans (add_le_add le_rfl
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hc') ?_)))
  refine (mul_le_mul_left ?_ _).trans ((one_mul _).trans_le
    (x.h.sizeD_mono x.η (Nat.sub_le m 1)))
  exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ x.datum.positive.le x.datum.small)

end Top

end SpatialLeaf

open SpatialLeaf in
/-- The table holds on every leaf with every large constant. -/
theorem table_eventually {Λ : SpatialConstants} {m : ℕ} (hm : 1 ≤ m) : ∀ᶠ c : ℝ in atTop,
    ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, SpatialTable x.h x.K x.B x.η m c x.s := by
  have hA : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      LowerRow x.h x.K x.B x.η m c x.s 0 x.A :=
    lower_eventually (V := fun x => x.A) (fun i hi => A_two' hi) (fun i hi => A_three hi)
      fun i hi => A_six hi
  have hk : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      LowerRow x.h x.K x.B x.η m c x.s 0 x.k :=
    lower_eventually (V := fun x => x.k) (fun i hi => (k_row 2 i).trans (A_two' hi))
      (fun i hi => (k_row 3 i).trans (A_three hi)) fun i hi => (k_row 6 i).trans (A_six hi)
  have hB : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      LowerRow x.h x.K x.B x.η m c x.s 1 x.B' :=
    lower_eventually (V := fun x => x.B') (fun i hi => B_two' hi) (fun i hi => B_three hi)
      fun i hi => B_six hi
  have hR : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      UpperRow x.h x.K x.B x.η m c x.s 0 x.R :=
    upper_eventually (V := fun x => x.R) (fun i hi => R_two hi) (fun i hi => R_three hi)
      fun i hi => R_six hi
  have hE : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      UpperRow x.h x.K x.B x.η m c x.s 1 x.E₀ :=
    upper_eventually (V := fun x => x.E₀) (fun i hi => E₀_two hi) (fun i hi => E₀_three hi)
      fun i hi => E₀_six hi
  have hA₀ : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      TemporalRow x.h x.K x.B x.η m c x.s x.A₀ :=
    temporal_eventually (V := fun x => x.A₀) (fun i hi => A₀_two hi) (fun i hi => A₀_three hi)
      fun i hi => A₀_six hi
  have ha : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      TemporalRow x.h x.K x.B x.η m c x.s x.a :=
    temporal_eventually (V := fun x => x.a) (fun i hi => (a_row 2 (i + 1)).trans (A₀_two hi))
      (fun i hi => (a_row 3 (i + 1)).trans (A₀_three hi)) fun i hi => (a_row 6 i).trans (A₀_six hi)
  have hq : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      TemporalRow x.h x.K x.B x.η m c x.s x.q :=
    temporal_eventually (V := fun x => x.q) (fun i hi => (q_row 2 (i + 1)).trans (A₀_two hi))
      (fun i hi => (q_row 3 (i + 1)).trans (A₀_three hi)) fun i hi => (q_row 6 i).trans (A₀_six hi)
  have h₄ : ∀ᶠ c : ℝ in atTop, ∀ i ∈ Icc 1 m, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      x.jets 2 i x.TB ≤ ENNReal.ofReal c * x.Q (i - 1) ∧
        x.jets 3 i x.TB ≤ ENNReal.ofReal c * x.Q i ∧ x.jets 6 i x.TB ≤ ENNReal.ofReal c * x.Q i :=
    (Set.finite_Icc 1 m).eventually_all.mpr fun i hi => ((eventually_bound (TB_two' hi.1 hi.2)).and
      ((eventually_bound (TB_three hi.1 hi.2)).and (eventually_bound (TB_six hi.2)))).mono
        fun c h x => ⟨h.1 x,h.2.1 x,h.2.2 x⟩
  have h₅ : ∀ᶠ c : ℝ in atTop, ∀ p ∈ {p | p ∈ [(3:ℝ≥0∞),6,⊤]},
      ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
        x.norm p x.a ≤ ENNReal.ofReal c * ENNReal.ofReal x.η := by
    refine (List.finite_toSet [(3:ℝ≥0∞),6,⊤]).eventually_all.mpr fun p hp => eventually_bound ?_
    simp only [mem_setOf_eq,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [a_low (by simp),a_low (by simp),a_top]
  have h₆ : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      x.norm 4 x.A₀ ≤ ENNReal.ofReal c * ENNReal.ofReal x.η ∧
        x.norm 6 x.A₀ ≤ ENNReal.ofReal c * x.Q 0 ∧ x.norm 6 x.TB ≤ ENNReal.ofReal c * x.Q 0 :=
    ((eventually_bound (A₀_low (by simp))).and
      ((eventually_bound ((A₀_low (by simp)).trans (eta_row 0))).and
        (eventually_bound (TB_low.trans (eta_row 0))))).mono fun c h x => ⟨h.1 x,h.2.1 x,h.2.2 x⟩
  have h₇ : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      x.jets 3 m x.A ≤ ENNReal.ofReal c *
          (x.h.sizeD x.K x.η (m - 1) ^ (1/2:ℝ) * x.jets 2 (m + 1) x.A ^ (1/2:ℝ)) ∧
        x.jets 3 (m - 1) x.R ≤ ENNReal.ofReal c *
          (x.h.sizeD x.K x.η (m - 1) ^ (1/2:ℝ) * x.jets 2 m x.R ^ (1/2:ℝ)) ∧
        x.jets 3 (m + 1) x.B' ≤ ENNReal.ofReal c *
          (x.h.sizeD x.K x.η (m - 1) ^ (1/2:ℝ) * x.jets 2 (m + 2) x.B' ^ (1/2:ℝ)) :=
    ((eventually_bound (adjacent_A hm)).and ((eventually_bound (adjacent_R hm)).and
      (eventually_bound (adjacent_B hm)))).mono fun c h x => ⟨h.1 x,h.2.1 x,h.2.2 x⟩
  have h₈ : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      x.h.topU x.K x.B m x.s + x.jets 2 (m + 1) x.A + x.jets 2 m x.R + x.jets 2 (m + 2) x.B' ≤
        ENNReal.ofReal c * x.Q m :=
    eventually_bound ((((U_row hm).add (A_two le_rfl)).add (R_two le_rfl)).add (B_two le_rfl))
  filter_upwards [hA,hk,hB,hR,hE,hA₀,ha,hq,h₄,h₅,h₆,h₇,h₈] with
    c hA hk hB hR hE hA₀ ha hq h₄ h₅ h₆ h₇ h₈ x
  exact {
    finite := x.Q_lt_top
    connection := hA x
    potential := hB x
    curvature := hR x
    error := hE x
    velocity := fun i hi hi' => h₄ i ⟨hi,hi'⟩ x
    bottom := (h₆ x).2
    temporal := hA₀ x
    low := ⟨(h₆ x).1,fun p hp => h₅ p hp x⟩
    second := hk x
    acceleration := ha x
    rotation := hq x
    adjacent := h₇ x
    total := (h₈ x).trans_eq (congrArg _ x.Q_top) }

open SpatialLeaf in
/-- **Lemma** `st:fd175-1:spatial-norms`. The constants depend only on `Λ` and `m`, and the constant
of the last estimate also on `δ`. -/
theorem spatial_norms (Λ : SpatialConstants) (m : ℕ) :
    (∃ c : ℝ, 1 ≤ c ∧ ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      SpatialTable D.h D.K D.B D.η m c s) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      ENNReal.ofReal D.η * D.h.topU D.K D.B m s ≤
        ENNReal.ofReal δ * (D.h.topX D.K m s + D.h.topY D.K m s + D.h.topZ D.K D.B m s) +
          ENNReal.ofReal c * D.h.sizeD D.K D.η m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨⟨1,le_rfl,fun D => absurd D.datum.order (by norm_num)⟩,
      fun δ _ => ⟨0,fun D => absurd D.datum.order (by norm_num)⟩⟩
  refine ⟨?_,fun δ hδ => ?_⟩
  · obtain ⟨c,h,hc⟩ := ((table_eventually.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).and
      (eventually_ge_atTop 1)).exists
    exact ⟨c,hc,fun D s => h ⟨D,s⟩⟩
  · have h₁ : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
        ENNReal.ofReal x.η * x.jets 3 m x.A ≤ ENNReal.ofReal δ * x.jets 2 (m + 1) x.A +
          ENNReal.ofReal c * x.h.sizeD x.K x.η m :=
      absorb_row hm (adjacent_A hm) (A_two le_rfl) hδ
    have h₂ : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
        ENNReal.ofReal x.η * x.jets 3 (m - 1) x.R ≤ ENNReal.ofReal δ * x.jets 2 m x.R +
          ENNReal.ofReal c * x.h.sizeD x.K x.η m :=
      absorb_row hm (adjacent_R hm) (R_two le_rfl) hδ
    have h₃ : ∀ᶠ c : ℝ in atTop, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
        ENNReal.ofReal x.η * x.jets 3 (m + 1) x.B' ≤ ENNReal.ofReal δ * x.jets 2 (m + 2) x.B' +
          ENNReal.ofReal c * x.h.sizeD x.K x.η m :=
      absorb_row hm (adjacent_B hm) (B_two le_rfl) hδ
    obtain ⟨c,h₁,h₂,h₃⟩ := (h₁.and (h₂.and h₃)).exists
    refine ⟨3 * c,fun D s => ?_⟩
    rw [FramedSlab.topU,mul_add,mul_add]
    refine (add_le_add (add_le_add (h₁ ⟨D,s⟩) (h₂ ⟨D,s⟩)) (h₃ ⟨D,s⟩)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num),show ENNReal.ofReal 3 = 3 by norm_num]
    change _ = ENNReal.ofReal δ * (SpatialLeaf.jets ⟨D,s⟩ 2 (m + 1) (A ⟨D,s⟩) +
      SpatialLeaf.jets ⟨D,s⟩ 2 m (R ⟨D,s⟩) + SpatialLeaf.jets ⟨D,s⟩ 2 (m + 2) (B' ⟨D,s⟩)) + _
    ring

end Curvature.Recovery
