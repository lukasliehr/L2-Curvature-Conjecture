import Curvature.Recovery.Datum.LeafBounds

/-!
# Bounds for spatially differentiated slice factors

Lemma `st:fd178-1:slice`. On every leaf over the cut the factors `d^h A`, `d^h A₀`, `d^h 𝐑`,
`d^h TA`, `d^(h+1) B` and `d^h TB` are bounded by the budgets `H_i` in the norms of the table. The
norms in `L²` are summands of `N_i` or belong to the items (ii) and (iv) of the datum. The norms in
`L⁶` and `L^∞` follow from the scalar inequalities of (i), and the norm in `L^{21/4}` follows by
interpolation.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm)
open Optical.FixedFace (Dominated)

variable {κ : ForcingConstants} {m : ℕ}

local notation "𝓜" => ForcingModel κ m

/-! ### The summands of `N_h` -/

section Summands

variable (h : ℕ)

private theorem summands (x : 𝓜) (s : x.K.interval) :
    x.jets 2 h x.R s + x.jets 2 (h + 1) x.A s + x.jets 2 h x.TA s + x.jets 2 (h + 2) x.B' s +
      x.jets 2 (h + 1) x.TB s ≤ x.N h := x.P.slab.slice_le_sizeN le_rfl s

theorem R_two : LeafBound 2 h (fun x : 𝓜 => x.R) fun x => x.N h :=
  .of_le fun x s => (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans
    (summands h x s)

theorem A_two : LeafBound 2 (h + 1) (fun x : 𝓜 => x.A) fun x => x.N h :=
  .of_le fun x s => (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans
    (summands h x s)

theorem TA_two : LeafBound 2 h (fun x : 𝓜 => x.TA) fun x => x.N h :=
  .of_le fun x s => (le_add_self.trans (le_self_add.trans le_self_add)).trans (summands h x s)

theorem B_two : LeafBound 2 (h + 2) (fun x : 𝓜 => x.B') fun x => x.N h :=
  .of_le fun x s => (le_add_self.trans le_self_add).trans (summands h x s)

theorem TB_two : LeafBound 2 (h + 1) (fun x : 𝓜 => x.TB) fun x => x.N h :=
  .of_le fun x s => le_add_self.trans (summands h x s)

end Summands

/-! ### The bounds of order zero -/

/-- `η` as an extended number. -/
abbrev eta (x : 𝓜) : ℝ≥0∞ := ENNReal.ofReal x.η

theorem eta_scale (x : 𝓜) (c : ℝ) (hc : 0 ≤ c) :
    ENNReal.ofReal (c * x.η) = ENNReal.ofReal c * x.eta := ENNReal.ofReal_mul hc

theorem low_nonneg : 0 ≤ κ.low := zero_le_one.trans κ.one_le_low

theorem A_low {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),6]) :
    LeafBound p 0 (fun x : 𝓜 => x.A) fun x => x.eta := by
  refine .of_real κ.low fun x s => ?_
  rw [jets_zero,← x.eta_scale _ low_nonneg]
  refine (x.P.slab.slice_le_top x.P.chart x.K x.datum.long x.smooth_A.continuous ?_ hp s).trans ?_
  · rcases List.mem_pair.mp hp with rfl | rfl <;> norm_num
  · exact (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans
      x.datum.coefficients

theorem A₀_low : LeafBound 6 0 (fun x : 𝓜 => x.A₀) fun x => x.eta := by
  refine .of_real κ.low fun x s => ?_
  rw [jets_zero,← x.eta_scale _ low_nonneg]
  refine (x.P.slab.slice_le_top x.P.chart x.K x.datum.long x.smooth_A₀.continuous (ps := [6])
    (by norm_num) (List.mem_singleton_self 6) s).trans ?_
  rw [Leaves.mixedMeet_single]
  exact (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans
    x.datum.coefficients

theorem A₀_grad_low {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),3]) :
    LeafBound p 1 (fun x : 𝓜 => x.A₀) fun x => x.eta := by
  refine .of_real κ.low fun x s => ?_
  rw [jets_one,← x.eta_scale _ low_nonneg]
  refine (x.P.slab.slice_le_top x.P.chart x.K x.datum.long x.smooth_A₀.grad.continuous ?_ hp
    s).trans ?_
  · rcases List.mem_pair.mp hp with rfl | rfl <;> norm_num
  · exact (le_add_self.trans (le_self_add.trans le_self_add)).trans x.datum.coefficients

theorem B_low {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),6]) :
    LeafBound p 1 (fun x : 𝓜 => x.B') fun x => x.eta := by
  refine .of_real κ.low fun x s => ?_
  rw [jets_one,← x.eta_scale _ low_nonneg]
  refine (x.P.slab.slice_le_top x.P.chart x.K x.datum.long x.smooth_B'.grad.continuous ?_ hp
    s).trans ?_
  · rcases List.mem_pair.mp hp with rfl | rfl <;> norm_num
  · exact (le_add_self.trans le_self_add).trans x.datum.coefficients

theorem TB_low : LeafBound 6 0 (fun x : 𝓜 => x.TB) fun x => x.eta := by
  refine .of_real κ.low fun x s => ?_
  rw [jets_zero,← x.eta_scale _ low_nonneg]
  refine (x.P.slab.slice_le_top x.P.chart x.K x.datum.long x.smooth_TB.continuous (ps := [6])
    (by norm_num) (List.mem_singleton_self 6) s).trans ?_
  rw [Leaves.mixedMeet_single]
  exact le_add_self.trans x.datum.coefficients

/-- The bounds (iv) of the derivatives of `A₀`, with the factor `η`. -/
theorem A₀_spatial {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),3]) {h : ℕ} (h₁ : 1 ≤ h) (hm : h ≤ m) :
    LeafBound p (h + 1) (fun x : 𝓜 => x.A₀) fun x => x.eta * x.H' h := by
  refine .of_real κ.spatial fun x s => ?_
  rw [← mul_assoc,← x.eta_scale _ (zero_le_one.trans κ.one_le_spatial)]
  refine (x.P.slab.slice_le_top x.P.chart x.K x.datum.long (x.smooth_A₀.jet (h + 1)).continuous ?_
    hp s).trans (le_add_self.trans (x.datum.spatial h h₁ hm))
  rcases List.mem_pair.mp hp with rfl | rfl <;> norm_num

/-- The derivative `d^(h+1) A₀` in `L²` and in `L³`. -/
theorem A₀_two {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),3]) {h : ℕ} (hm : h ≤ m) :
    LeafBound p (h + 1) (fun x : 𝓜 => x.A₀) fun x => x.H' h := by
  rcases Nat.eq_zero_or_pos h with rfl | h₁
  · exact (A₀_grad_low hp).weaken fun x => x.eta_le_H 0
  · exact (A₀_spatial hp h₁ hm).weaken fun x => mul_le_of_le_one_left' x.eta_le_one

/-! ### The norms in `L⁶` and `L^∞` -/

section Table

variable {h : ℕ}

private theorem H_lt (hm : h ≤ m) (x : 𝓜) : x.H' h < ⊤ := (x.budgets_lt_top hm).1

private theorem N_lt (hm : h ≤ m) (x : 𝓜) : x.N h < ⊤ := (x.quantities_lt_top hm).2.1

theorem A_six (hm : h ≤ m) : LeafBound 6 h (fun x : 𝓜 => x.A) fun x => x.H' h := by
  cases h with
  | zero => exact (A_low (by simp)).weaken fun x => x.eta_le_H 0
  | succ k =>
    exact ((A_two (k + 1)).weaken fun x => x.N_le_H _).six (fun x => x.smooth_A) (H_lt hm)
      fun x s => .inl ((A_two k).lt_top (N_lt (by omega) x) s)

theorem A₀_six (hm : h ≤ m) : LeafBound 6 h (fun x : 𝓜 => x.A₀) fun x => x.H' h := by
  cases h with
  | zero => exact A₀_low.weaken fun x => x.eta_le_H 0
  | succ k =>
    exact (A₀_two (by simp) hm).six (fun x => x.smooth_A₀) (H_lt hm)
      fun x s => .inl ((A₀_two (by simp) (by omega)).lt_top (H_lt (h := k) (by omega) x) s)

theorem R_six (hm : h + 1 ≤ m) : LeafBound 6 h (fun x : 𝓜 => x.R) fun x => x.H' (h + 1) :=
  ((R_two (h + 1)).weaken fun x => x.N_le_H _).six (fun x => x.smooth_R) (H_lt hm)
    fun x s => .inl ((R_two h).lt_top (N_lt (by omega) x) s)

theorem TA_six (hm : h + 1 ≤ m) : LeafBound 6 h (fun x : 𝓜 => x.TA) fun x => x.H' (h + 1) :=
  ((TA_two (h + 1)).weaken fun x => x.N_le_H _).six (fun x => x.smooth_TA) (H_lt hm)
    fun x s => .inl ((TA_two h).lt_top (N_lt (by omega) x) s)

theorem B_six (hm : h ≤ m) : LeafBound 6 (h + 1) (fun x : 𝓜 => x.B') fun x => x.H' h := by
  cases h with
  | zero => exact (B_low (by simp)).weaken fun x => x.eta_le_H 0
  | succ k =>
    exact ((B_two (k + 1)).weaken fun x => x.N_le_H _).six (fun x => x.smooth_B') (H_lt hm)
      fun x s => .inl ((B_two k).lt_top (N_lt (by omega) x) s)

theorem TB_six (hm : h ≤ m) : LeafBound 6 h (fun x : 𝓜 => x.TB) fun x => x.H' h := by
  cases h with
  | zero => exact TB_low.weaken fun x => x.eta_le_H 0
  | succ k =>
    exact ((TB_two (k + 1)).weaken fun x => x.N_le_H _).six (fun x => x.smooth_TB) (H_lt hm)
      fun x s => .inl ((TB_two k).lt_top (N_lt (by omega) x) s)

theorem A_top (hm : h + 1 ≤ m) : LeafBound ⊤ h (fun x : 𝓜 => x.A) fun x => x.H' (h + 1) :=
  ((A_six (by omega)).weaken fun x => x.H_mono h.le_succ).top (fun x => x.smooth_A) (A_six hm)
    (H_lt hm)

theorem A₀_top (hm : h + 1 ≤ m) : LeafBound ⊤ h (fun x : 𝓜 => x.A₀) fun x => x.H' (h + 1) :=
  ((A₀_six (by omega)).weaken fun x => x.H_mono h.le_succ).top (fun x => x.smooth_A₀) (A₀_six hm)
    (H_lt hm)

theorem R_top (hm : h + 2 ≤ m) : LeafBound ⊤ h (fun x : 𝓜 => x.R) fun x => x.H' (h + 2) :=
  ((R_six (by omega)).weaken fun x => x.H_mono (h + 1).le_succ).top (fun x => x.smooth_R)
    (R_six hm) (H_lt hm)

theorem TA_top (hm : h + 2 ≤ m) : LeafBound ⊤ h (fun x : 𝓜 => x.TA) fun x => x.H' (h + 2) :=
  ((TA_six (by omega)).weaken fun x => x.H_mono (h + 1).le_succ).top (fun x => x.smooth_TA)
    (TA_six hm) (H_lt hm)

theorem B_top (hm : h + 1 ≤ m) : LeafBound ⊤ (h + 1) (fun x : 𝓜 => x.B') fun x => x.H' (h + 1) :=
  ((B_six (by omega)).weaken fun x => x.H_mono h.le_succ).top (fun x => x.smooth_B') (B_six hm)
    (H_lt hm)

theorem TB_top (hm : h + 1 ≤ m) : LeafBound ⊤ h (fun x : 𝓜 => x.TB) fun x => x.H' (h + 1) :=
  ((TB_six (by omega)).weaken fun x => x.H_mono h.le_succ).top (fun x => x.smooth_TB) (TB_six hm)
    (H_lt hm)

/-- `d^(h+1) B` in `L²` with the budget `H_h`, by (ii) for `h = 0` and by `N_(h-1)` for `h ≥ 1`. -/
theorem B_two_H (h : ℕ) : LeafBound 2 (h + 1) (fun x : 𝓜 => x.B') fun x => x.H' h := by
  cases h with
  | zero => exact (B_low (by simp)).weaken fun x => x.eta_le_H 0
  | succ k => exact (B_two k).weaken fun x => (x.N_le_H k).trans (x.H_mono k.le_succ)

private theorem exponent : ENNReal.ofReal (1 - 13/14) / 2 + ENNReal.ofReal (13/14) / 6 =
    ((21/4 : ℝ≥0∞))⁻¹ := by
  have h₁ : ENNReal.ofReal (1 - 13/14) / 2 = ENNReal.ofReal (1/28) := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h₂ : ENNReal.ofReal (13/14) / 6 = ENNReal.ofReal (13/84) := by
    rw [show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp,← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h₃ : (21/4 : ℝ≥0∞) = ENNReal.ofReal (21/4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [h₁,h₂,h₃,← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private theorem endpoint {ι : Type*} [Fintype ι] {r : ℕ} {U : ∀ x : 𝓜, x.M → ι → ℝ}
    {f : 𝓜 → ℝ≥0∞} (hU : ∀ x, SmoothArray x.I (U x)) (h₂ : LeafBound 2 r U f)
    (h₆ : LeafBound 6 r U f) : LeafBound (21/4) r U f :=
  LeafBound.between (θ := 13/14) hU h₂ h₆ (by norm_num) exponent

/-- The four arrays of the top order in `L^{21/4}`. -/
theorem endpoints : LeafBound (21/4) m (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A)
      (fun x => x.H' m) ∧
    LeafBound (21/4) m (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A₀) (fun x => x.H' m) ∧
    LeafBound (21/4) (m + 1) (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.B') (fun x => x.H' m) ∧
    LeafBound (21/4) m (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TB) (fun x => x.H' m) := by
  rcases Nat.eq_zero_or_pos m with rfl | h₁
  · have he (x : ForcingModel.{u₁,u₂,u₃} κ 0) : False := absurd x.datum.order (by norm_num)
    exact ⟨.of_le fun x => (he x).elim,.of_le fun x => (he x).elim,.of_le fun x => (he x).elim,
      .of_le fun x => (he x).elim⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h₁
  have hN (x : ForcingModel.{u₁,u₂,u₃} κ (k + 1)) : x.N k ≤ x.H' (k + 1) :=
    (x.N_le_H k).trans (x.H_mono k.le_succ)
  exact ⟨endpoint (fun x => x.smooth_A) ((A_two k).weaken hN) (A_six le_rfl),
    endpoint (fun x => x.smooth_A₀) ((A₀_two (by simp) (by omega)).weaken fun x =>
      x.H_mono k.le_succ) (A₀_six le_rfl),
    endpoint (fun x => x.smooth_B') (B_two_H (k + 1)) (B_six le_rfl),
    endpoint (fun x => x.smooth_TB) ((TB_two k).weaken hN) (TB_six le_rfl)⟩

end Table

/-! ### The table -/

/-- `‖d^r U‖_{L^∞_t L^p} ≲ f` with one constant for all data. By `Leaves.mixed_entry_le` this
bounds every scalar entry of `d^r U`. -/
def TopBound {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (r : ℕ)
    (U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ)
    (f : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞) : Prop :=
  (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed ⊤ p (jet x.C r (U x))) ≲ f

/-- The table of Lemma `st:fd178-1:slice`. The index of the budget is at most `m` in every entry. -/
structure SliceTable (κ : ForcingConstants) (m : ℕ) : Prop where
  A_six : ∀ h ≤ m, TopBound 6 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A) fun x => x.H' h
  A_top : ∀ h, h + 1 ≤ m →
    TopBound ⊤ h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A) fun x => x.H' (h + 1)
  A_two : ∀ h, 1 ≤ h → h - 1 ≤ m →
    TopBound 2 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A) fun x => x.H' (h - 1)
  A_zero : TopBound 2 0 (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A) fun x => x.H' 0
  A₀_six : ∀ h ≤ m, TopBound 6 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A₀) fun x => x.H' h
  A₀_top : ∀ h, h + 1 ≤ m →
    TopBound ⊤ h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A₀) fun x => x.H' (h + 1)
  A₀_two : ∀ h, 1 ≤ h → h - 1 ≤ m →
    TopBound 2 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A₀) fun x => x.H' (h - 1)
  A₀_three : ∀ h, 1 ≤ h → h - 1 ≤ m →
    TopBound 3 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A₀) fun x => x.H' (h - 1)
  R_six : ∀ h, h + 1 ≤ m →
    TopBound 6 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.R) fun x => x.H' (h + 1)
  R_top : ∀ h, h + 2 ≤ m →
    TopBound ⊤ h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.R) fun x => x.H' (h + 2)
  R_two : ∀ h ≤ m, TopBound 2 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.R) fun x => x.H' h
  TA_six : ∀ h, h + 1 ≤ m →
    TopBound 6 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TA) fun x => x.H' (h + 1)
  TA_top : ∀ h, h + 2 ≤ m →
    TopBound ⊤ h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TA) fun x => x.H' (h + 2)
  TA_two : ∀ h ≤ m, TopBound 2 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TA) fun x => x.H' h
  B_six : ∀ h ≤ m,
    TopBound 6 (h + 1) (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.B') fun x => x.H' h
  B_top : ∀ h, h + 1 ≤ m →
    TopBound ⊤ (h + 1) (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.B') fun x => x.H' (h + 1)
  B_two : ∀ h ≤ m,
    TopBound 2 (h + 1) (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.B') fun x => x.H' h
  TB_six : ∀ h ≤ m, TopBound 6 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TB) fun x => x.H' h
  TB_top : ∀ h, h + 1 ≤ m →
    TopBound ⊤ h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TB) fun x => x.H' (h + 1)
  TB_two : ∀ h, 1 ≤ h → h - 1 ≤ m →
    TopBound 2 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TB) fun x => x.H' (h - 1)
  /-- `d^m A`, `d^m A₀`, `d^m dB` and `d^m TB` in `L^{21/4}` -/
  A_end : TopBound (21/4) m (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A) fun x => x.H' m
  A₀_end : TopBound (21/4) m (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A₀) fun x => x.H' m
  B_end : TopBound (21/4) (m + 1) (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.B') fun x => x.H' m
  TB_end : TopBound (21/4) m (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TB) fun x => x.H' m

/-- **Lemma** `st:fd178-1:slice`. The constants depend only on the order and the parameters of the
datum and on the order `h` of the derivative. -/
theorem slice_table (κ : ForcingConstants) (m : ℕ) : SliceTable.{u₁,u₂,u₃} κ m where
  A_six _ h := (A_six h).mixed ⊤
  A_top _ h := (A_top h).mixed ⊤
  A_two h h₁ _ := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h₁
    exact ((A_two k).weaken fun x => x.N_le_H k).mixed ⊤
  A_zero := ((A_low (by simp)).weaken fun x => x.eta_le_H 0).mixed ⊤
  A₀_six _ h := (A₀_six h).mixed ⊤
  A₀_top _ h := (A₀_top h).mixed ⊤
  A₀_two h h₁ hm := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h₁
    exact (A₀_two (by simp) hm).mixed ⊤
  A₀_three h h₁ hm := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h₁
    exact (A₀_two (by simp) hm).mixed ⊤
  R_six _ h := (R_six h).mixed ⊤
  R_top _ h := (R_top h).mixed ⊤
  R_two h _ := ((R_two h).weaken fun x => x.N_le_H h).mixed ⊤
  TA_six _ h := (TA_six h).mixed ⊤
  TA_top _ h := (TA_top h).mixed ⊤
  TA_two h _ := ((TA_two h).weaken fun x => x.N_le_H h).mixed ⊤
  B_six _ h := (B_six h).mixed ⊤
  B_top _ h := (B_top h).mixed ⊤
  B_two h _ := (B_two_H h).mixed ⊤
  TB_six _ h := (TB_six h).mixed ⊤
  TB_top _ h := (TB_top h).mixed ⊤
  TB_two h h₁ _ := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h₁
    exact ((TB_two k).weaken fun x => x.N_le_H k).mixed ⊤
  A_end := endpoints.1.mixed ⊤
  A₀_end := endpoints.2.1.mixed ⊤
  B_end := endpoints.2.2.1.mixed ⊤
  TB_end := endpoints.2.2.2.mixed ⊤

end Curvature.Recovery.ForcingModel
