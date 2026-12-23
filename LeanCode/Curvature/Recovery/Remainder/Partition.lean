import Curvature.Recovery.CapWords.Restart
import Curvature.Recovery.Remainder.Forcing

/-!
# Closure of the order `m` on a cut with the left cap fixed

Lemma `st:fd179-1:partition`. On `I = [a,b]` the number `Q(r) = D_m(a) + 𝓛_m([a,r])` at most doubles
over a time step of length `1/p`, where `p ≥ max(1, 8 A_m² e₀²)`. Indeed the increment of `𝓛_m` is
bounded by `√(2/p) J_m([a,r]) ≤ √(2/p) A_m η Q(r) ≤ Q(r)/2`. Hence `Q(b) ≤ 2^p D_m(a)`, which closes
the forcing inequalities, and the restart proposition bounds `D_m` on all of `I`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open CapWords (cap_restart one_le_restartConstant restartConstant)

/-! ### Steps of a fixed length -/

/-- If the increments of `L` over times at most `δ` are bounded by half of `D + L` at the right end,
then `D + L` is at most `2^i D` at the distance `i δ` from the left end. -/
theorem doubling {a b δ D : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hD : 0 ≤ D) {L : Icc a b → ℝ}
    (h₀ : L ⟨a,left_mem_Icc.mpr hab⟩ = 0)
    (h : ∀ r r' : Icc a b, r' < r → (r : ℝ) - r' ≤ δ → L r - L r' ≤ (D + L r) / 2) (i : ℕ) :
    ∀ r : Icc a b, (r : ℝ) - a ≤ i * δ → D + L r ≤ 2 ^ i * D := by
  induction i with
  | zero =>
    intro r hr
    have : r = ⟨a,left_mem_Icc.mpr hab⟩ := Subtype.ext (le_antisymm (by simpa using hr) r.2.1)
    rw [this,h₀]
    simp
  | succ i ih =>
    intro r hr
    rcases r.2.1.eq_or_lt with ha | ha
    · have : r = ⟨a,left_mem_Icc.mpr hab⟩ := Subtype.ext ha.symm
      rw [this,h₀,add_zero]
      exact le_mul_of_one_le_left hD (one_le_pow₀ one_le_two)
    · let r' : Icc a b := ⟨max a (r - δ),le_max_left _ _,
        max_le hab ((sub_le_self _ hδ.le).trans r.2.2)⟩
      have h₁ : r' < r := max_lt ha (sub_lt_self _ hδ)
      have h₂ : (r : ℝ) - r' ≤ δ := by
        have : (r : ℝ) - δ ≤ r' := le_max_right _ _
        linarith
      have h₃ : (r' : ℝ) - a ≤ i * δ := by
        rw [sub_le_iff_le_add]
        refine max_le ?_ ?_
        · have : 0 ≤ (i : ℝ) * δ := by positivity
          linarith
        · push_cast at hr
          linarith
      have h₄ := h r r' h₁ h₂
      have h₅ := ih r' h₃
      rw [pow_succ]
      linarith

/-- The cut `[r,s]` inside a cut -/
def ClosedCut.sub {J : Time.Interval} (K : ClosedCut J) {r s : ℝ} (h₁ : K.left ≤ r) (h : r ≤ s)
    (h₂ : s ≤ K.right) : ClosedCut J := ⟨r,s,h,(Icc_subset_Icc h₁ h₂).trans K.subset⟩

namespace IntervalModel

variable {κ : IntervalConstants} (x : IntervalModel.{u₁,u₂,u₃} κ) {m : ℕ} {K : ClosedCut x.P.J}

/-- The budget `Q_m` on a cut is at most `2^p D_m(a)` if the forcing inequality for `J_m` holds with
the constant `A` on all cuts of positive length and `√(2/p) A η ≤ 1/2`. -/
theorem sizeQ_le (hm : 1 ≤ m) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ K : ClosedCut x.P.J, K.left < K.right →
      x.P.slab.sizeJ K x.B m ≤ ENNReal.ofReal (A * x.η) * x.sizeQ m K) {p : ℕ} (hp : 1 ≤ p)
    (hs : √(2 / p) * (A * x.η) ≤ 1/2) (K : ClosedCut x.P.J) :
    x.sizeQ m K ≤ ENNReal.ofReal (2 ^ p) * x.P.slab.sizeD K x.η m := by
  haveI := x.P.secondCountable
  have d := x.datum
  have hη := d.low.positive.le
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp
  have hD : x.P.slab.sizeD K x.η m < ⊤ := (d.finite_fields K m).2 K.start
  set D := (x.P.slab.sizeD K x.η m).toReal with hD'
  have eD : x.P.slab.sizeD K x.η m = ENNReal.ofReal D := (ENNReal.ofReal_toReal hD.ne).symm
  have hD₀ : 0 ≤ D := ENNReal.toReal_nonneg
  have ad := d.additive m hm
  let L : Icc K.left K.right → ℝ := fun r => x.A m (K.sub le_rfl r.2.1 r.2.2)
  have hL (r) : 0 ≤ L r := ad.nonneg _
  have key : ∀ r r' : Icc K.left K.right, r' < r → (r : ℝ) - r' ≤ 1 / p →
      L r - L r' ≤ (D + L r) / 2 := by
    intro r r' hr hδ
    let K₁ := K.sub le_rfl r.2.1 r.2.2
    let K₂ := K.sub r'.2.1 (Subtype.coe_le_coe.mpr hr.le) r.2.2
    have h₁ : L r - L r' = x.A m K₂ := by
      rw [sub_eq_iff_eq_add',← ad.add (K.sub le_rfl r'.2.1 r'.2.2) K₂ K₁ rfl rfl rfl]
    have h₂ : x.P.slab.sizeJ K₂ x.B m ≤ ENNReal.ofReal (A * x.η * (D + L r)) := by
      have hK : Icc K₂.left K₂.right ⊆ Icc K₁.left K₁.right := Icc_subset_Icc_left r'.2.1
      refine (x.P.slab.sizeJ_nested x.P.long hK x.B m).trans
        ((hJ K₁ (r'.2.1.trans_lt hr)).trans_eq ?_)
      have : x.sizeQ m K₁ = ENNReal.ofReal (D + L r) := by
        rw [ENNReal.ofReal_add hD₀ (hL r),← eD]
        rfl
      rw [this,← ENNReal.ofReal_mul (by positivity)]
    have h₃ : √(2 * ((r : ℝ) - r')) ≤ √(2 / p) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hδ zero_le_two
    have h₄ : ENNReal.ofReal (x.A m K₂) ≤ ENNReal.ofReal (√(2 / p) * (A * x.η * (D + L r))) := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact (d.majorant m hm K₂ hr).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h₃) h₂)
    have h₅ : 0 ≤ D + L r := add_nonneg hD₀ (hL r)
    have h₆ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h₄
    rw [h₁]
    calc x.A m K₂ ≤ √(2 / p) * (A * x.η) * (D + L r) := by linarith
      _ ≤ 1/2 * (D + L r) := mul_le_mul_of_nonneg_right hs h₅
      _ = _ := by ring
  have h₀ : L ⟨K.left,left_mem_Icc.mpr K.le⟩ = 0 := ad.point K.start
  have h₁ := doubling K.le (by positivity) hD₀ h₀ key p ⟨K.right,right_mem_Icc.mpr K.le⟩ (by
    rw [mul_one_div_cancel hp₀.ne']
    have hl := K.subset (left_mem_Icc.mpr K.le)
    have hr := K.subset (right_mem_Icc.mpr K.le)
    have hw := x.P.width
    change K.right - K.left ≤ 1
    have h₂ : 0 ≤ K.left := hl.1
    have h₃ : K.right ≤ x.S := hr.2
    linarith)
  have h₂ : x.sizeQ m K = ENNReal.ofReal (D + x.A m K) := by
    rw [ENNReal.ofReal_add hD₀ (ad.nonneg K),← eD]
    rfl
  rw [h₂,eD,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h₁

end IntervalModel

/-- **Lemma** `st:fd179-1:partition`. For every threshold `ρ` of the recovery at `C_l` the constant
`C_m = c` depends only on `C_l`, the constants `L` and `C_S` of the cap data, `C_at`, `C_{at,m}`, on
`m`, `e₀` and the numbers `C_j` with `1 ≤ j < m`. The left end of the cut is arbitrary. The proof
does not need `e₀ ∈ (0,1]`. -/
theorem cut_closure (κ : IntervalConstants) {ρ : ℝ}
    (hρ : RecoveryThreshold.{u₁,u₂,u₃} κ.low ρ) {m : ℕ} (hm : 1 ≤ m) (Cj : ℕ → ℝ)
    (hC : ∀ j, 1 ≤ j → j < m → 1 ≤ Cj j) (e₀ : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {κ' : IntervalConstants}, κ'.low = κ.low → κ'.cap = κ.cap →
      κ'.embedding = κ.embedding → κ'.base = κ.base → κ'.wave m = κ.wave m →
      ∀ {Cj' : ℕ → ℝ}, (∀ j, 1 ≤ j → j < m → Cj' j = Cj j) →
      ∀ x : IntervalModel.{u₁,u₂,u₃} κ', x.LowerBound m Cj' → x.η ≤ min e₀ ρ →
      ∀ (K : ClosedCut x.P.J) (hK : K.left < K.right),
        OrderEstimates x.P x.W x.η c m K hK := by
  obtain ⟨A,hA,hf⟩ := cut_forcing κ hρ hm Cj hC
  let p : ℕ := ⌈max 1 (8 * A ^ 2 * e₀ ^ 2)⌉₊
  have hp' : max 1 (8 * A ^ 2 * e₀ ^ 2) ≤ (p : ℝ) := Nat.le_ceil _
  have hp₁ : (1:ℝ) ≤ p := (le_max_left _ _).trans hp'
  have hp₂ : 8 * A ^ 2 * e₀ ^ 2 ≤ p := (le_max_right _ _).trans hp'
  have hp : 1 ≤ p := by exact_mod_cast hp₁
  have hp₀ : (0:ℝ) < p := zero_lt_one.trans_le hp₁
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have h2 : (1:ℝ) ≤ 2 ^ p := one_le_pow₀ one_le_two
  let k : ℕ → ℝ := fun j => if j = 0 then κ.low else if j < m then Cj j else A * 2 ^ p
  have hk₀ : k 0 = κ.low := if_pos rfl
  have hk₁ (j) (h₁ : 1 ≤ j) (h₂ : j < m) : k j = Cj j :=
    (if_neg (by omega)).trans (if_pos h₂)
  have hkm : k m = A * 2 ^ p := (if_neg (by omega)).trans (if_neg (lt_irrefl _))
  have hAp : 1 ≤ A * 2 ^ p := one_le_mul_of_one_le_of_one_le hA h2
  have hk (j) (hj : j ≤ m) : 1 ≤ k j := by
    rcases Nat.eq_zero_or_pos j with rfl | h₁
    · exact hk₀ ▸ κ.one_le_low
    rcases hj.eq_or_lt with rfl | h₂
    · exact hkm ▸ hAp
    · exact hk₁ j h₁ h₂ ▸ hC j h₁ h₂
  let R := restartConstant m κ.cap κ.embedding fun i => k i
  have hR : 1 ≤ R := one_le_restartConstant m κ.one_le_cap κ.one_le_embedding fun i =>
    zero_le_one.trans (hk i (by omega))
  refine ⟨1 + R + 2 * (A * 2 ^ p),by linarith,?_⟩
  intro κ' e₁ e₂ e₃ e₄ e₅ Cj' hC' x hl hη K hK
  have d := x.datum
  have h₀ := d.low.positive
  have hs : √(2 / p) * (A * x.η) ≤ 1/2 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have h₁ : x.η ^ 2 ≤ e₀ ^ 2 := pow_le_pow_left₀ h₀.le (hη.trans (min_le_left _ _)) 2
    have h₂ : 8 * (A * x.η) ^ 2 ≤ p := by
      refine le_trans ?_ hp₂
      nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg A)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hp₀]
    linarith
  have key := hf e₁ e₄ e₅ hC' x hl (hη.trans (min_le_right _ _))
  have hQ := x.sizeQ_le hm hA₀ (fun K hK => le_self_add.trans (key K hK).2.2) hp hs K
  obtain ⟨f₁,f₂,f₃⟩ := key K hK
  have hx {a : ℝ} (ha : 0 ≤ a) : ENNReal.ofReal a * x.sizeQ m K ≤
      ENNReal.ofReal (a * 2 ^ p) * x.P.slab.sizeD K x.η m := by
    rw [ENNReal.ofReal_mul ha,mul_assoc]
    exact mul_le_mul_right hQ _
  have g₁ := f₁.trans (hx hA₀)
  have g₂ := f₂.trans (hx (by positivity))
  have g₃ := f₃.trans (hx (by positivity))
  have hr := (cap_restart m k hk (e₂ ▸ e₃ ▸ d.cap) K).2.2 fun j hj => ?_
  · constructor
    · refine (add_le_add g₁ (iSup_le fun s => hr s m le_rfl)).trans ?_
      change _ + ENNReal.ofReal R * x.P.slab.sizeD K x.η m ≤ _
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by linarith)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
    · refine le_trans (le_of_eq (by ring)) ((add_le_add g₃ g₂).trans ?_)
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      nlinarith [mul_nonneg (add_nonneg zero_le_one (zero_le_one.trans hR)) h₀.le]
  · refine (x.P.slab.cutSize_le_sizeN K x.B j).trans ?_
    change _ ≤ ENNReal.ofReal (k j) * x.P.slab.sizeD K x.η j
    rcases Nat.eq_zero_or_pos j with rfl | h₁
    · rw [hk₀]
      refine ((sizeN_whole x.P x.B K 0).trans (le_self_add.trans d.low.wave.energy)).trans ?_
      rw [e₁,ENNReal.ofReal_mul (zero_le_one.trans κ.one_le_low)]
      exact mul_le_mul_right (x.P.slab.le_sizeD x.η 0) _
    rcases hj.eq_or_lt with rfl | h₂
    · rw [hkm]
      exact (le_self_add.trans (le_self_add.trans le_self_add)).trans g₁
    · rw [hk₁ j h₁ h₂,← hC' j h₁ h₂]
      exact (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans
        (hl j h₁ h₂ K hK).fields

end Curvature.Recovery
