import Curvature.Recovery.Order.LapseMultiplier
import Curvature.Recovery.Order.TemporalDatum
import Curvature.Recovery.Remainder.Hessian
import Curvature.Recovery.Remainder.Words

/-!
# The time derivatives of the remainders `E_m`

Theorem `st:a25-temporal-remainder:slice`. The time bracket bounds the jets of `T(d^rA)`, `T(d^rB)`
and `TE_r` in `L⁶` by the budgets. The differences `D_r = TE_r - d^r w`, `w = TE₀`, satisfy a
recursion whose sources are products of two factors, both in `L⁶`. Hence `D_m` is bounded in `L³` by
`η Q_m` on every leaf, and the bound of `d^m w` gives the bound of `TE_m`. Since all constants are
uniform in the leaves, the bounds hold for the ordinary and for the essential suprema in time.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm)
open Leafwise (size exponent_two)
open Optical.FixedFace (Dominated)

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ} {κ : Type*} [Fintype κ]

/-- Hölder's inequality for two small quantities. -/
theorem Small.mul {p q r : ℝ≥0∞} {G₁ G₂ G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
    {f₁ f₂ : (Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) → ℝ≥0∞} (hr : p⁻¹ + q⁻¹ = r⁻¹)
    (h₁ : Small p G₁ f₁) (h₂ : Small q G₂ f₂) (hG : (fun x => G₁ x * G₂ x) ≲ G) :
    Small r G fun z => f₁ z * f₂ z := by
  obtain ⟨w₁,r₁,d₁,s₁⟩ := h₁
  obtain ⟨w₂,r₂,d₂,s₂⟩ := h₂
  exact ⟨_,r₁.mul r₂,d₁.mul d₂,(Leafwise.size_mul hr r₁ r₂ s₁ s₂).trans hG⟩

/-- The jets of the zero array vanish. -/
theorem jetLength_zero (i : ℕ) (z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) :
    jetLength i (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) (_ : x.M) (_ : κ) => (0:ℝ)) z = 0 := by
  obtain ⟨x,y⟩ := z
  rw [jetLength_eq]
  have h : jet x.C i (fun (_ : x.M) (_ : κ) => (0:ℝ)) (x.map y) = 0 := funext fun ⟨w,b⟩ =>
    composite_sum (κ := Unit) (fun i => x.C.smooth i) _ ∅ (f := fun _ _ => 0)
      (fun _ => .constant 0) (x.map y)
  rw [h]
  simp [arrayNorm]

section Rows

variable (hm : 1 ≤ m) {i n : ℕ}
include hm

theorem X_six (hi : i ≤ m) : Small 6 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q i)
    (jetLength i firstX) :=
  .of_size (jetLength_regular (fun x => x.smooth_firstX) i) (jets_size (firstX_six hm hi))

theorem H_six (hi : i ≤ m) : Small 6 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q i)
    (jetLength i bothH) :=
  .of_size (jetLength_regular (fun x => x.smooth_bothH) i) (jets_size (bothH_six hm hi))

theorem H_top (hi : i < m) : Small ⊤ (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q (i + 1))
    (jetLength i bothH) :=
  .of_size (jetLength_regular (fun x => x.smooth_bothH) i) (jets_size (bothH_top hm hi))

theorem Z_six (hi : i < m) : Small 6 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q (i + 1))
    (jetLength i allZ) :=
  .of_size (jetLength_regular (fun x => x.smooth_allZ) i) (jets_size (allZ_six hm hi))

/-! ### Time derivatives of jets in `L⁶` -/

/-- The jets of `T(d^rU)` in `L⁶`, if the jets of `TU` and `dU` of the order `i` cost the budget
`Q_{i+d}`. -/
theorem time_jet_six {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
    (hU : ∀ x, SmoothArray x.I (U x)) {d : ℕ}
    (h₁ : ∀ i n, i + d = n → n ≤ m → Small 6 (fun x => x.Q n)
      (jetLength i fun x => Recovery.time x.C (U x)))
    (h₂ : ∀ i n, i + d = n → n ≤ m → Small 6 (fun x => x.Q n) (jetLength (i + 1) U)) :
    ∀ r i n, i + r + d = n → n ≤ m → Small 6 (fun x => x.Q n)
      (jetLength i fun x => Recovery.time x.C (jet x.C r (U x)))
  | 0, i, n, h, hn => by
    rw [show (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => Recovery.time x.C (jet x.C 0 (U x))) =
      fun x => jet x.C 0 (Recovery.time x.C (U x)) from funext fun x => time_jet_zero x.C (U x),
      jetLength_jet]
    exact h₁ (i + 0) n (by omega) hn
  | r + 1, i, n, h, hn => by
    have hs (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := (hU x).jet (C := x.C) r
    have hT (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := (hs x).time (C := x.C)
    have hb (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I
        (bracketList x.C (jet x.C r (U x))) :=
      (hT x).grad.joined (((Slot.a_X.smooth x).tensor (hT x)).joined
        ((Slot.bracket_H.smooth x).tensor (hs x).grad))
    have he : (⊤:ℝ≥0∞)⁻¹ + 6⁻¹ = 6⁻¹ := by rw [ENNReal.inv_top,zero_add]
    rw [show (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => Recovery.time x.C (jet x.C (r + 1) (U x))) =
      fun x p => LinearMap.funLeft ℝ ℝ (wordHead r)
        (bracketSum (bracketList x.C (jet x.C r (U x)) p)) from
          funext fun x => time_jet_step x.C (hU x) r]
    refine Small.bare (Small.linear (fun x => linear_smooth bracketSum (hb x)) _
      (Small.linear hb bracketSum (Small.joined (by norm_num) ?_
        (Small.joined (by norm_num) ?_ ?_))))
    · refine (time_jet_six hU h₁ h₂ r (i + 1) n (by omega) hn).congr fun z => (one_mul _).trans ?_
      exact congrFun (jetLength_grad i _) z
    · refine Small.two (by norm_num) (Slot.a_X.trans Slot.X_H) (.refl hT) fun s s' hs => ?_
      exact (Small.mul he (H_top hm (by omega)) (time_jet_six hU h₁ h₂ r s' (s' + r + d) rfl
        (by omega)) (((weight_product (by omega)).trans (Q_row (by omega))))).congr
          fun z => one_mul _
    · refine Small.two (by norm_num) Slot.bracket_H (.refl fun x => (hs x).grad) fun s s' hs => ?_
      refine (Small.mul he (H_top hm (by omega)) (h₂ (s' + r) (s' + r + d) rfl (by omega))
        ((weight_product (by omega)).trans (Q_row (by omega)))).congr fun z =>
          (one_mul _).trans (congrArg (jetLength s bothH z * ·) ?_)
      rw [jetLength_grad,jetLength_jet]
      exact congrArg (jetLength · U z) (by omega)

/-- The jets of `T(d^rA)` in `L⁶`. -/
theorem time_A_six (r : ℕ) (h : i + r + 1 = n) (hn : n ≤ m) :
    Small 6 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q n)
      (jetLength i fun x => Recovery.time x.C (jet x.C r x.A)) :=
  time_jet_six hm (d := 1) (fun x => x.smooth_A)
    (fun i n h hn => ((Z_six hm (by omega)).mono (Slot.TA_Z.le i)).weaken (Q_row h.le))
    (fun i n h hn => ((X_six hm (by omega)).mono (Slot.A_X.le (i + 1))).weaken (Q_row h.le))
    r i n h hn

/-- The jets of `T(d^rB)` in `L⁶`. -/
theorem time_B_six (r : ℕ) (h : i + r = n) (hn : n ≤ m) :
    Small 6 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q n)
      (jetLength i fun x => Recovery.time x.C (jet x.C r x.B')) :=
  time_jet_six hm (d := 0) (fun x => x.smooth_B')
    (fun i n h hn => ((H_six hm (by omega)).mono (Slot.TB_H.le i)).weaken (Q_row h.le))
    (fun i n h hn => ((X_six hm (by omega)).mono (.trans (.of_le fun z =>
      (congrFun (jetLength_grad i fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.B') z).ge)
        (Slot.dB_X.le i))).weaken (Q_row h.le)) r i n h hn

/-- The jets of `T(d(d^rB))` in `L⁶`. -/
theorem time_grad_six (r : ℕ) (h : i + r + 1 = n) (hn : n ≤ m) :
    Small 6 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q n)
      (jetLength i fun x => Recovery.time x.C (grad x.C (jet x.C r x.B'))) := by
  rw [show (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => Recovery.time x.C
      (grad x.C (jet x.C r x.B'))) = fun x p => LinearMap.funLeft ℝ ℝ (wordCons r)
        (Recovery.time x.C (jet x.C (r + 1) x.B') p) from
          funext fun x => time_grad_jet x.C x.smooth_B' r]
  exact (time_B_six hm (r + 1) (by omega) hn).mono
    (jetLength_linear _ (fun x => (x.smooth_B'.jet (r + 1)).time) i)

end Rows

/-! ### The remainders `E_r` -/

/-- The remainders `E_r` as an array on the slab. -/
abbrev wordErrors (r : ℕ) (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := jetError x.C x.B.B r

theorem smooth_wordErrors (r : ℕ) (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :
    SmoothArray x.I (x.wordErrors r) := jetError_smooth x.C x.B.smooth r

theorem grad_jet_X (r : ℕ) :
    Below r (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => grad x.C (jet x.C r x.B')) firstX :=
  ⟨fun x => (x.smooth_B'.jet r).grad,fun i => by
    rw [jetLength_grad,jetLength_jet,show i + 1 + r = i + r + 1 by omega,← jetLength_grad]
    exact Slot.dB_X.le (i + r)⟩

/-- The jets of `E_r` are bounded by the jets of `X`. -/
theorem wordErrors_X (r : ℕ) :
    Below r (wordErrors.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) r) firstX := by
  have h := ((Slot.A_X.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m).jet r fun i => .refl _).joined
    (grad_jet_X r)).linear (errorWords r)
  rwa [show (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) p => errorWords r
    (joined (jet x.C r x.A) (grad x.C (jet x.C r x.B')) p)) = wordErrors r from
      funext fun x => (jetError_words x.C x.B.B r).symm] at h

section Differences

variable (hm : 1 ≤ m) {i n : ℕ}
include hm

/-- The jets of `TE_r` in `L⁶`. -/
theorem time_error_six (r : ℕ) (h : i + r + 1 = n) (hn : n ≤ m) :
    Small 6 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q n)
      (jetLength i fun x => Recovery.time x.C (x.wordErrors r)) := by
  have hs (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :=
    (x.smooth_A.jet (C := x.C) r).joined ((x.smooth_B'.jet (C := x.C) r).grad (C := x.C))
  rw [show (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => Recovery.time x.C (x.wordErrors r)) =
    fun x p => errorWords r (joined (Recovery.time x.C (jet x.C r x.A))
      (Recovery.time x.C (grad x.C (jet x.C r x.B'))) p) from funext fun x => by
        rw [wordErrors,jetError_words x.C x.B.B r]
        refine funext fun p => (TimeSource.time_linear x.C _ (hs x) p).trans ?_
        rw [TimeSource.time_joined]
        rfl]
  refine Small.bare (Small.linear (fun x => (x.smooth_A.jet r).time.joined
    (x.smooth_B'.jet r).grad.time) _ (Small.joined (by norm_num) ?_ ?_))
  · exact (time_A_six hm r h hn).congr fun z => one_mul _
  · exact (time_grad_six hm r h hn).congr fun z => one_mul _

/-- **The differences** `D_r = TE_r - d^r w` in `L³`. -/
theorem defect_small : ∀ r i, i + r ≤ m → Small 3 (totalSize.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m))
    (jetLength i fun x => defect x.C x.B.B r)
  | 0, i, _ => by
    rw [show (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => defect x.C x.B.B 0) = fun _ _ _ => 0 from
      funext fun x => defect_zero x.C x.B.B]
    exact (Small.zero 3 _).congr fun z => jetLength_zero i z
  | r + 1, i, h => by
    have he : (6:ℝ≥0∞)⁻¹ + 6⁻¹ = 3⁻¹ :=
      exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp : (1:ℝ≥0∞) ≤ 3 := by norm_num
    have hw (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := x.smooth_wordErrors r
    have hT (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := (hw x).time (C := x.C)
    have hB (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := (x.smooth_B'.jet (C := x.C) r).grad (C := x.C)
    have hD (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I (defect x.C x.B.B r) :=
      fun a => (hT x a).sub ((x.smooth_errorTime.jet (C := x.C) r) a)
    have hl (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I
        (joined (grad x.C (defect x.C x.B.B r)) (defectList x.C x.B.B r)) :=
      (hD x).grad.joined (((Slot.a_X.smooth x).tensor (hT x)).joined
        ((Slot.bracket_H.smooth x).tensor (hw x).grad))
    have h₁ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := x.smooth_TA.tensor (hB x)
    have h₂ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :=
      x.smooth_A.tensor ((hB x).time (C := x.C))
    rw [show (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => defect x.C x.B.B (r + 1)) = _ from
      funext fun x => defect_step x.C x.B.smooth r]
    refine Small.bare (Small.linear (fun x => (linear_smooth bracketSum (hl x)).joined
      fun c => (h₁ x c).add (h₂ x c)) (errorStep r) (Small.joined hp
        (Small.linear hl bracketSum (Small.joined hp ?_ (Small.joined hp ?_ ?_)))
          (Small.plus hp h₁ h₂ ?_ ?_)))
    · refine (defect_small r (i + 1) (by omega)).congr fun z => (one_mul _).trans ?_
      exact congrFun (jetLength_grad i _) z
    · refine Small.two hp Slot.a_X (.refl hT) fun s s' hs => ?_
      exact (Small.mul he (X_six hm (by omega)) (time_error_six hm r (i := s') rfl (by omega))
        (weight_two (by omega)).1).congr fun z => one_mul _
    · refine Small.two hp Slot.bracket_H ((wordErrors_X r).grad (e := r + 1) fun j =>
        .of_le fun z => (congrArg (jetLength · firstX z) (by omega)).le) fun s s' hs => ?_
      exact (Small.mul he (H_six hm (by omega)) (X_six hm (by omega))
        (weight_two (by omega)).1).congr fun z => one_mul _
    · refine Small.two hp Slot.TA_Z (grad_jet_X r) fun s s' hs => ?_
      exact (Small.mul he (Z_six hm (by omega)) (X_six hm (by omega))
        (weight_two (by omega)).1).congr fun z => one_mul _
    · refine Small.two hp Slot.A_X (.refl fun x => (hB x).time) fun s s' hs => ?_
      exact (Small.mul he (X_six hm (by omega)) (time_grad_six hm r (i := s') rfl (by omega))
        (weight_two (by omega)).1).congr fun z => one_mul _

/-- `TE_m` in `L³`. -/
theorem time_error_three : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.norm 3 (Recovery.time x.C (x.wordErrors m))) ≲ totalSize := by
  have hw (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := x.smooth_errorTime.jet (C := x.C) m
  have hD (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I (defect x.C x.B.B m) :=
    fun a => ((x.smooth_wordErrors m).time (C := x.C) a).sub (hw x a)
  have h₁ : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 m x.errorTime) ≲ totalSize :=
    .le_of (fun x => le_add_self) (errorTime_top hm)
  have h₂ : Small 3 (totalSize.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m))
      (jetLength 0 fun x => jet x.C m x.errorTime) := by
    rw [jetLength_jet,zero_add]
    exact .of_size (jetLength_regular (fun x => x.smooth_errorTime) m) (jets_size h₁)
  have h := (Small.bare (Small.plus (by norm_num) hD hw ((defect_small hm m 0 (by omega)).congr
    fun z => one_mul _) (h₂.congr fun z => one_mul _))).size_le
  rw [size_jetLength] at h
  refine .le_of (fun x => ?_) h
  refine le_of_eq ((congrArg (x.norm 3) (funext fun q => funext fun a => ?_)).trans
    (x.jets_zero 3 _).symm)
  exact (sub_add_cancel _ _).symm

end Differences

end SpatialLeaf

/-! ### Suprema in time -/

/-- A bound on every leaf is a bound of the essential supremum in time. -/
theorem time_essential_le {J : Time.Interval} {f : J → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ s, f s ≤ a) :
    eLpNorm f ⊤ (SliceMeasurable.timeMeasure J) ≤ a := by
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall h)

open SpatialLeaf in
/-- The bounds of `st:a25-temporal-remainder:slice` on every leaf. -/
theorem temporal_remainder_leaf (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      let w := time D.C (curlError D.C D.B.B)
      (D.h.over D.K).meet (jet D.C m w) [2,3] s + (D.h.over D.K).slice (3/2) (jet D.C (m + 1) w) s +
          (D.h.over D.K).slice 3 (time D.C (jetError D.C D.B.B m)) s ≤
        ENNReal.ofReal c * (ENNReal.ofReal D.η * (D.h.sizeN D.K D.B m + D.h.sizeD D.K D.η m)) := by
  by_cases hm : 1 ≤ m
  · obtain ⟨c,h₁,hc⟩ := (((errorTime_top.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).add
      (errorTime_second hm)).add (time_error_three hm)).bound
    refine ⟨c,h₁,fun D s => ?_⟩
    let x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m := ⟨D,s⟩
    have h := hc x
    rw [totalSize,x.Q_top] at h
    refine le_trans (le_of_eq ?_) h
    have h₃ : (D.h.over D.K).meet (jet D.C m x.errorTime) [2,3] s =
        x.jets 2 m x.errorTime + x.jets 3 m x.errorTime :=
      congrArg (x.jets 2 m x.errorTime + ·) (add_zero _)
    exact congrArg (· + x.jets (3/2) (m + 1) x.errorTime +
      x.norm 3 (Recovery.time x.C (x.wordErrors m))) h₃
  · exact ⟨1,le_rfl,fun D _ => (hm D.datum.order).elim⟩

/-- **Theorem** `st:a25-temporal-remainder:slice`. For `w = TE₀` the sum of the norms of `d^m w` in
`L^∞_t(L² ∩ L³)`, of `d^(m+1)w` in `L^∞_t L^(3/2)` and of `TE_m` in `L^∞_t L³` is at most
`C η (N_m + D_m)`, with one constant for all data with the fixed parameters. The same bound holds
with ordinary suprema in time. The slice norms are Borel functions of time. The text has the case
`Λ.low = Λ.zero` and the cut `K = J`. -/
theorem temporal_remainder_slab (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m,
      let w := time D.C (curlError D.C D.B.B)
      let a := ENNReal.ofReal c *
        (ENNReal.ofReal D.η * (D.h.sizeN D.K D.B m + D.h.sizeD D.K D.η m))
      (D.h.over D.K).mixedMeet (jet D.C m w) ⊤ [2,3] +
          (D.h.over D.K).mixed ⊤ (3/2) (jet D.C (m + 1) w) +
          (D.h.over D.K).mixed ⊤ 3 (time D.C (jetError D.C D.B.B m)) ≤ a ∧
      (⨆ s, (D.h.over D.K).meet (jet D.C m w) [2,3] s) +
          (D.h.over D.K).sup (3/2) (jet D.C (m + 1) w) +
          (D.h.over D.K).sup 3 (time D.C (jetError D.C D.B.B m)) ≤ a ∧
      Measurable ((D.h.over D.K).meet (jet D.C m w) [2,3]) ∧
      Measurable ((D.h.over D.K).slice (3/2) (jet D.C (m + 1) w)) ∧
      Measurable ((D.h.over D.K).slice 3 (time D.C (jetError D.C D.B.B m))) := by
  obtain ⟨c,h₁,hc⟩ := temporal_remainder_leaf.{u₁,u₂,u₃,u₄} Λ m
  refine ⟨3 * c,by linarith,fun D => ?_⟩
  intro w a
  let b := ENNReal.ofReal c * (ENNReal.ofReal D.η * (D.h.sizeN D.K D.B m + D.h.sizeD D.K D.η m))
  have ha : b + b + b = a := by
    change _ = ENNReal.ofReal (3 * c) * _
    rw [ENNReal.ofReal_mul (by norm_num),mul_assoc,ENNReal.ofReal_ofNat]
    ring
  have hw : SmoothArray D.I w := (curlError_smooth D.C D.B.smooth).time
  have hE : SmoothArray D.I (time D.C (jetError D.C D.B.B m)) :=
    (jetError_smooth D.C D.B.smooth m).time
  have k₁ s : (D.h.over D.K).meet (jet D.C m w) [2,3] s ≤ b :=
    (le_self_add.trans le_self_add).trans (hc D s)
  have k₂ s : (D.h.over D.K).slice (3/2) (jet D.C (m + 1) w) s ≤ b :=
    (le_add_self.trans le_self_add).trans (hc D s)
  have k₃ s : (D.h.over D.K).slice 3 (time D.C (jetError D.C D.B.B m)) s ≤ b :=
    le_add_self.trans (hc D s)
  refine ⟨?_,?_,D.h.profile_meet D.K D.chart (hw.jet m) _,D.h.profile D.K D.chart (hw.jet _) _,
    D.h.profile D.K D.chart hE _⟩
  · exact (add_le_add (add_le_add (time_essential_le k₁) (time_essential_le k₂))
      (time_essential_le k₃)).trans_eq ha
  · exact (add_le_add (add_le_add (iSup_le k₁) (iSup_le k₂)) (iSup_le k₃)).trans_eq ha

end Curvature.Recovery
