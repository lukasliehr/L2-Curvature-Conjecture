import Curvature.Recovery.Datum.ReferenceForcing
import Curvature.Recovery.Remainder.ForcingData

/-!
# The forcing inequality before absorption

Lemma `st:fd179-1:forcing`. On a cut `I = [a,b]` of positive length put `Q_m = D_m(a) + 𝓛_m(I)`.
The wave estimate, the recovery on the cut and the top forcing estimate for the reference forcing
datum of the cut bound the quantities of the order `m` successively by `Q_m`. The datum has the
parameters `Λ = K = 2`, `L = 10 (C_l + C_at + 1)`, `L_j = C_j` and a number `L_sp` above `C'_m` and
all the `C_j`. Its finiteness tests use neither `J_m` nor the bound of `𝓛_m` by `J_m`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

/-- The parameters of the reference forcing datum on a cut, for `C_l = c`, `C_at = a`, `C'_m = s`
and the numbers `C_j`. -/
@[reducible] def cutForcing (c a s : ℝ) (m : ℕ) (Cj : ℕ → ℝ) : ForcingConstants where
  metric := 2
  phase := 2
  low := max 1 (10 * (c + a + 1))
  spatial := max 1 (s + ∑ j ∈ Finset.range m, max 1 (Cj j))
  step j := max 1 (Cj j)
  one_le_low := le_max_left _ _
  one_le_spatial := le_max_left _ _
  one_le_step _ := le_max_left _ _

/-- The property of the threshold `ρ_t` in `st:fd179-1:recovery` for the constant `C_l = c`. For
every order `m ≥ 1` and all numbers `C_j ≥ 1`, `1 ≤ j < m`, there are constants `C_sp` and `C'_m`
with the two bounds of the recovery for all interval data with `η ≤ ρ`. -/
def RecoveryThreshold (c ρ : ℝ) : Prop := 0 < ρ ∧ ρ ≤ 1 ∧
  ∀ {m : ℕ}, 1 ≤ m → ∀ Cj : ℕ → ℝ, (∀ i, 1 ≤ i → i < m → 1 ≤ Cj i) →
    ∃ c₁ c₂ : ℝ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ ∀ {κ : IntervalConstants}, κ.low = c →
      ∀ x : IntervalModel.{u₁,u₂,u₃} κ, x.LowerBound m Cj → x.η ≤ ρ →
      ∀ K : ClosedCut x.P.J, K.left < K.right →
        x.P.slab.sizeN K x.B m ≤ ENNReal.ofReal c₁ *
          (x.P.slab.sizeE x.P.long x.Φ K x.B m + x.P.slab.sizeD K x.η m) ∧
        x.P.slab.sizeX K x.B m + x.P.slab.sizeY K x.B m + x.P.slab.sizeV₀ K m +
            x.P.slab.sizeV₁ K m ≤ ENNReal.ofReal (c₂ * x.η) *
          (x.P.slab.sizeN K x.B m + x.P.slab.sizeD K x.η m)

/-- By `st:fd179-1:recovery` there is a threshold for every `C_l ≥ 1`. -/
theorem recovery_threshold {c : ℝ} (hc : 1 ≤ c) : ∃ ρ : ℝ, RecoveryThreshold.{u₁,u₂,u₃} c ρ :=
  interval_recovery hc

namespace IntervalModel

variable {κ : IntervalConstants} (x : IntervalModel.{u₁,u₂,u₃} κ) {m : ℕ} {Cj : ℕ → ℝ}
  {K : ClosedCut x.P.J}

/-- `Q_m = D_m(a) + 𝓛_m(I)` on a cut `I = [a,b]` -/
def sizeQ (m : ℕ) (K : ClosedCut x.P.J) : ℝ≥0∞ :=
  x.P.slab.sizeD K x.η m + ENNReal.ofReal (x.A m K)

/-- The signed data on a cut are the entry data of the forcing datum. -/
abbrev entries (hK : K.left < K.right) : EntryData x.P K x.B x.Φ := fun j => some (x.W K hK j)

/-- The data of a recovery interval form a reference forcing datum `st:fd178-1:datum` on every cut
of positive length. The hypothesis `hr` is the second bound of the recovery at the order `m`. -/
theorem forcing_datum {c a s : ℝ} (hc : κ.low = c) (ha : κ.base = a) (hm : 1 ≤ m)
    (hl : x.LowerBound m Cj) (hK : K.left < K.right) (hs : 1 ≤ s)
    (hr : x.P.slab.sizeX K x.B m + x.P.slab.sizeY K x.B m + x.P.slab.sizeV₀ K m +
      x.P.slab.sizeV₁ K m ≤ ENNReal.ofReal (s * x.η) *
        (x.P.slab.sizeN K x.B m + x.P.slab.sizeD K x.η m)) :
    ForcingDatum (κ := cutForcing c a s m Cj) x.P K x.B x.Φ (x.entries hK) m x.η := by
  subst hc ha
  have d := x.datum
  have h := d.low
  have hη := h.positive.le
  have h₁ := h.one_le
  have h₂ := κ.one_le_base
  have hL : 10 * (κ.low + κ.base + 1) ≤ max 1 (10 * (κ.low + κ.base + 1)) := le_max_right _ _
  have hf := d.finite_wave hm hK
  have hC (j : ℕ) (hj : j < m) :
      Cj j ≤ max 1 (s + ∑ j ∈ Finset.range m, max 1 (Cj j)) := by
    have := Finset.single_le_sum (f := fun j => max 1 (Cj j))
      (fun i _ => zero_le_one.trans (le_max_left 1 (Cj i))) (Finset.mem_range.mpr hj)
    exact ((le_max_right 1 (Cj j)).trans (this.trans (by linarith))).trans (le_max_right _ _)
  have hx (j : ℕ) : x.P.slab.sizeR K x.B j +
      (x.P.slab.over K).mixedMeet (jet x.C (j + 1) (temporalField x.C)) ⊤ [2,3] ≤
        x.P.slab.sizeX K x.B j := le_self_add
  have hfin := d.finite_fields K m
  refine ⟨hm,h.positive,h.small,hK,h.normalized,d.phases,h.faces,
    ⟨hfin.2 K.start,hfin.1,(le_self_add.trans le_self_add).trans_lt hf,?_,le_add_self.trans_lt hf⟩,
    fun s => (h.leaf _).cap.forcing ?_ ?_,?_,(low_coefficients h K).trans ?_,
    (low_acceleration h hK).trans ?_,(low_remainder h).trans ?_,fun j hj hj' => ?_,
    fun j hj hj' => ?_,fun j hj hj' => ?_⟩
  · exact ((le_add_self.trans le_self_add).trans hr).trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hfin.1,hfin.2 K.start⟩))
  · exact le_trans (by linarith) hL
  · exact le_trans (by linarith) hL
  · rw [add_assoc (_ + _)]
    refine (add_le_add (low_fields h K) (d.base K hK)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_trans (by linarith) hL) hη)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_trans (by linarith) hL) hη)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_trans (by linarith) hL) hη)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_trans (by linarith) hL)
      (sq_nonneg _))
  · refine le_trans ?_ ((hl j hj hj' K hK).fields.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _))
    exact (add_le_add le_self_add le_rfl).trans le_self_add
  · refine le_trans ?_ ((hl j hj hj' K hK).forcing.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hη)) _))
    rw [add_comm]
    exact ((add_le_add le_add_self le_rfl).trans le_self_add).trans
      (le_self_add.trans le_self_add)
  · rcases hj'.eq_or_lt with rfl | hj'
    · refine ((hx _).trans (le_self_add.trans (le_self_add.trans le_self_add))).trans
        (hr.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right ?_ hη)) _))
      refine le_trans ?_ (le_max_right _ _)
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
        zero_le_one.trans (le_max_left _ _))
    · refine ((hx _).trans (le_add_self.trans le_self_add)).trans
        ((hl j hj hj' K hK).forcing.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hC j hj') hη)) le_add_self))

end IntervalModel

private theorem scaled {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (Q : ℝ≥0∞) :
    ENNReal.ofReal a * Q + ENNReal.ofReal b * Q = ENNReal.ofReal (a + b) * Q := by
  rw [← add_mul,← ENNReal.ofReal_add ha hb]

/-- **Lemma** `st:fd179-1:forcing`. For every threshold `ρ` of the recovery at `C_l` the constant
`A_m = A` depends only on `C_l`, `C_at`, `C_{at,m}`, on `m` and on the numbers `C_j` with
`1 ≤ j < m`. It is the same for all data, all cuts of positive length and all chosen families. -/
theorem cut_forcing (κ : IntervalConstants) {ρ : ℝ}
    (hρ : RecoveryThreshold.{u₁,u₂,u₃} κ.low ρ) {m : ℕ} (hm : 1 ≤ m) (Cj : ℕ → ℝ)
    (hC : ∀ j, 1 ≤ j → j < m → 1 ≤ Cj j) : ∃ A : ℝ, 1 ≤ A ∧
      ∀ {κ' : IntervalConstants}, κ'.low = κ.low → κ'.base = κ.base → κ'.wave m = κ.wave m →
      ∀ {Cj' : ℕ → ℝ}, (∀ j, 1 ≤ j → j < m → Cj' j = Cj j) →
      ∀ x : IntervalModel.{u₁,u₂,u₃} κ', x.LowerBound m Cj' → x.η ≤ ρ →
      ∀ (K : ClosedCut x.P.J) (hK : K.left < K.right),
        x.P.slab.sizeN K x.B m + x.P.slab.sizeE x.P.long x.Φ K x.B m + x.P.slab.sizeS K x.B m +
            FramedSlab.sizeP (some (x.W K hK m)) ≤ ENNReal.ofReal A * x.sizeQ m K ∧
        x.P.slab.sizeV₀ K m + x.P.slab.sizeV₁ K m + x.P.slab.sizeX K x.B m +
            x.P.slab.sizeY K x.B m ≤ ENNReal.ofReal (A * x.η) * x.sizeQ m K ∧
        x.P.slab.sizeJ K x.B m + x.P.slab.sizeG K x.B m ≤
          ENNReal.ofReal (A * x.η) * x.sizeQ m K := by
  let T : ℕ → ℝ := fun j => if 1 ≤ j ∧ j < m then Cj j else 1
  have hT (j) (h₁ : 1 ≤ j) (h₂ : j < m) : T j = Cj j := if_pos ⟨h₁,h₂⟩
  obtain ⟨c₁,c₂,k₁,k₂,hr⟩ := hρ.2.2 hm T fun j h₁ h₂ => (hT j h₁ h₂).symm ▸ hC j h₁ h₂
  obtain ⟨f,k₃,hf⟩ := ForcingModel.forcing_estimate.{u₁,u₂,u₃}
    (cutForcing κ.low κ.base c₂ m T) m
  have k₀ := κ.one_le_wave m hm
  set a := κ.wave m
  let n := c₁ * (a + 1)
  let y := c₂ * (n + 1)
  have hn : 1 ≤ n := by nlinarith
  have hy : 1 ≤ y := by nlinarith
  refine ⟨(a + n) + y + f * (a + n + y + a + 1),?_,?_⟩
  · nlinarith
  intro κ' e₁ e₂ e₃ Cj' hC' x hl hη K hK
  have hl' : x.LowerBound m T := fun j h₁ h₂ => by
    rw [hT j h₁ h₂,← hC' j h₁ h₂]
    exact hl j h₁ h₂
  have h₀ := x.datum.low.positive.le
  obtain ⟨r₁,r₂⟩ := hr e₁ x hl' hη K hK
  have d := x.forcing_datum e₁ e₂ hm hl' hK k₂ r₂
  have hF := hf { C := x.C, S := x.S, P := x.P, K := K, B := x.B, Φ := x.Φ, W := x.entries hK,
                  η := x.η, datum := d }
  change x.P.slab.sizeJ K x.B m + x.P.slab.sizeG K x.B m ≤ ENNReal.ofReal f *
    (ENNReal.ofReal x.η * (x.P.slab.sizeE x.P.long x.Φ K x.B m + x.P.slab.sizeN K x.B m +
      x.P.slab.sizeV₀ K m + FramedSlab.sizeP (some (x.W K hK m)) + x.P.slab.sizeD K x.η m)) at hF
  set Q := x.sizeQ m K
  have hD : x.P.slab.sizeD K x.η m ≤ ENNReal.ofReal 1 * Q := by
    rw [ENNReal.ofReal_one,one_mul]
    exact le_self_add
  have q₁ : x.P.slab.sizeE x.P.long x.Φ K x.B m + x.P.slab.sizeS K x.B m +
      FramedSlab.sizeP (some (x.W K hK m)) ≤ ENNReal.ofReal a * Q := by
    have := x.datum.wave m hm K hK
    rwa [e₃] at this
  have q₂ : x.P.slab.sizeN K x.B m ≤ ENNReal.ofReal n * Q := by
    refine (r₁.trans (mul_le_mul_right (add_le_add ((le_self_add.trans le_self_add).trans q₁)
      hD) _)).trans_eq ?_
    rw [scaled (by linarith) zero_le_one,← mul_assoc,← ENNReal.ofReal_mul (by linarith)]
  have q₃ : x.P.slab.sizeV₀ K m + x.P.slab.sizeV₁ K m + x.P.slab.sizeX K x.B m +
      x.P.slab.sizeY K x.B m ≤ ENNReal.ofReal (y * x.η) * Q := by
    refine le_trans (le_of_eq (by ring)) ((r₂.trans (mul_le_mul_right (add_le_add q₂ hD)
      _)).trans_eq ?_)
    rw [scaled (by linarith) zero_le_one,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine congrArg (ENNReal.ofReal · * Q) ?_
    simp only [y]
    ring
  have q₄ : x.P.slab.sizeJ K x.B m + x.P.slab.sizeG K x.B m ≤
      ENNReal.ofReal (f * (a + n + y + a + 1) * x.η) * Q := by
    have hV : x.P.slab.sizeV₀ K m ≤ ENNReal.ofReal y * Q :=
      ((le_self_add.trans (le_self_add.trans le_self_add)).trans q₃).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by linarith)
          x.datum.low.small)) _)
    refine (hF.trans (mul_le_mul_right (mul_le_mul_right (add_le_add (add_le_add (add_le_add
      (add_le_add ((le_self_add.trans le_self_add).trans q₁) q₂) hV) (le_add_self.trans q₁)) hD)
        _) _)).trans_eq ?_
    rw [scaled (by linarith) (by linarith),scaled (by linarith) (by linarith),
      scaled (by linarith) (by linarith),scaled (by linarith) zero_le_one,← mul_assoc,← mul_assoc,
      ← ENNReal.ofReal_mul (by linarith),← ENNReal.ofReal_mul (by positivity)]
    refine congrArg (ENNReal.ofReal · * Q) ?_
    ring
  have hg : 0 ≤ f * (a + n + y + a + 1) := by positivity
  refine ⟨?_,q₃.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith) h₀)) _),q₄.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) h₀)) _)⟩
  refine le_trans (le_of_eq (by ring)) ((add_le_add q₁ q₂).trans ?_)
  rw [scaled (by linarith) (by linarith)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end Curvature.Recovery
