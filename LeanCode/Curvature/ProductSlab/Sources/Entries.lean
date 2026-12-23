import Curvature.ProductSlab.Sources.MixedRules

/-!
# Skew arrays of connection entries

For `st:fd158-1:provisional` and `st:fm158-1:source-products`. A skew array of functions has boosts,
ordered rotations and independent pairs. Its derivatives along a smooth field form an array of the
same kind, so one identity between the lengths holds for `A₀`, `TA₀`, `dA₀` and `dTA₀`. Every entry
of the connection and of its derivatives is at most the length of the independent pairs.
-/

open Module Set
open scoped ContDiff
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Family lower sign sign_mul sign_succ)
open Framed (len len_nonneg)
open Strategy (Pair)

/-- A skew array of functions on the slab with its boosts, its ordered rotations and its independent
pairs. -/
structure SkewParts (s : ℝ) (G : Fin 4 → Fin 4 → ChartPoint → ℝ) (a : Fin 3 → ChartPoint → ℝ)
    (q : Fin 3 × Fin 3 → ChartPoint → ℝ) (P : Pair → ChartPoint → ℝ) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (G i j) (slab s)
  skew : ∀ i j, ∀ y ∈ slab s, G i j y = -G j i y
  boost : ∀ i, ∀ y ∈ slab s, a i y = -G 0 i.succ y
  rotation : ∀ p, ∀ y ∈ slab s, q p y = G p.1.succ p.2.succ y
  pair : ∀ p : Pair, ∀ y ∈ slab s, P p y = G p.val.1 p.val.2 y

variable {s : ℝ} {z : ChartPoint}

theorem len_d_sq (B : Fields s) {ι : Type*} [Fintype ι] (U : ι → ChartPoint → ℝ) (y : ChartPoint) :
    len (B.d U) y ^ 2 =
      ∑ l : Fin 3, len (fun i y => fderivWithin ℝ (U i) (slab s) y (B.e l.succ y)) y ^ 2 := by
  refine (DivCurl.arrayNorm_sq _).trans ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun l _ => (DivCurl.arrayNorm_sq _).symm

/-- One direction of the frame derivatives. -/
theorem len_direction_le (B : Fields s) {ι : Type*} [Fintype ι] (U : ι → ChartPoint → ℝ)
    (l : Fin 3) (y : ChartPoint) :
    len (fun i y => fderivWithin ℝ (U i) (slab s) y (B.e l.succ y)) y ≤ len (B.d U) y :=
  arrayNorm_injective (φ := fun i : ι => (l,i)) (fun _ _ h => congrArg Prod.snd h)
    fun p => B.d U p y

/-- The derivative of a multiple. -/
theorem Framed.deriv_scale (B : Framed s) {f g : ChartPoint → ℝ} {c : ℝ}
    (h : ∀ y ∈ slab s, f y = c * g y) (hg : ContDiffOn ℝ ∞ g (slab s)) (hz : z ∈ slab s)
    (v : ChartPoint) :
    fderivWithin ℝ f (slab s) z v = c * fderivWithin ℝ g (slab s) z v := by
  rw [fderivWithin_congr (fun y hy => h y hy) (h z hz),
    fderivWithin_const_mul (B.unique z hz) (hg.differentiableOn (by simp) z hz)]
  rfl

private theorem of_square {x a q : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (h : 2 * x ^ 2 = 2 * a ^ 2 + q ^ 2) : a ≤ x ∧ q ≤ √2 * x ∧ x ≤ q + a := by
  refine ⟨(sq_le_sq₀ ha hx).mp (by nlinarith [sq_nonneg q]),
    (sq_le_sq₀ hq (mul_nonneg (Real.sqrt_nonneg 2) hx)).mp ?_,
    (sq_le_sq₀ hx (add_nonneg hq ha)).mp (by nlinarith [sq_nonneg q,mul_nonneg hq ha])⟩
  rw [mul_pow,Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg a]

namespace SkewParts

variable {G : Fin 4 → Fin 4 → ChartPoint → ℝ} {a : Fin 3 → ChartPoint → ℝ}
    {q : Fin 3 × Fin 3 → ChartPoint → ℝ} {P : Pair → ChartPoint → ℝ} (H : SkewParts s G a q P)
include H

/-- Derivatives along a smooth field form a skew array again. -/
theorem along (B : Framed s) {V : ChartPoint → ChartPoint} (hV : ContDiffOn ℝ ∞ V (slab s)) :
    SkewParts s (fun i j y => fderivWithin ℝ (G i j) (slab s) y (V y))
      (fun i y => fderivWithin ℝ (a i) (slab s) y (V y))
      (fun p y => fderivWithin ℝ (q p) (slab s) y (V y))
      (fun p y => fderivWithin ℝ (P p) (slab s) y (V y)) where
  smooth i j := ((H.smooth i j).fderivWithin B.unique (by simp)).clm_apply hV
  skew i j y hy := (B.deriv_scale (c := -1)
    (fun y hy => (H.skew i j y hy).trans (neg_one_mul _).symm) (H.smooth j i) hy (V y)).trans
      (neg_one_mul _)
  boost i y hy := (B.deriv_scale (c := -1)
    (fun y hy => (H.boost i y hy).trans (neg_one_mul _).symm) (H.smooth 0 i.succ) hy (V y)).trans
      (neg_one_mul _)
  rotation p y hy := by rw [fderivWithin_congr (fun y hy => H.rotation p y hy) (H.rotation p y hy)]
  pair p y hy := by rw [fderivWithin_congr (fun y hy => H.pair p y hy) (H.pair p y hy)]

variable (hz : z ∈ slab s)
include hz

/-- The independent pairs count the boosts once and the ordered rotations with the factor `1/2`. -/
theorem square : 2 * len P z ^ 2 = 2 * len a z ^ 2 + len q z ^ 2 := by
  have h := Framed.sum_pairs (fun i j => G i j z) fun i j => H.skew i j z hz
  have h₀ : G 0 0 z = 0 := by linarith [H.skew 0 0 z hz]
  have h₁ (i : Fin 3) : ∑ j : Fin 4, G i.succ j z ^ 2 =
      G 0 i.succ z ^ 2 + ∑ j : Fin 3, G i.succ j.succ z ^ 2 := by
    rw [Fin.sum_univ_succ,H.skew i.succ 0 z hz,neg_sq]
  have h₂ : ∑ j : Fin 4, G 0 j z ^ 2 = ∑ i : Fin 3, G 0 i.succ z ^ 2 := by
    rw [Fin.sum_univ_succ,h₀,zero_pow two_ne_zero,zero_add]
  have e₁ : len a z ^ 2 = ∑ i : Fin 3, G 0 i.succ z ^ 2 :=
    (DivCurl.arrayNorm_sq _).trans (Finset.sum_congr rfl fun i _ => by
      rw [H.boost i z hz,neg_sq])
  have e₂ : len q z ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, G i.succ j.succ z ^ 2 := by
    refine (DivCurl.arrayNorm_sq _).trans ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [H.rotation (i,j) z hz]
  have e₃ : len P z ^ 2 = ∑ p : Pair, G p.val.1 p.val.2 z ^ 2 :=
    (DivCurl.arrayNorm_sq _).trans (Finset.sum_congr rfl fun p _ => by rw [H.pair p z hz])
  rw [Fintype.sum_prod_type,Fin.sum_univ_succ] at h
  simp only [h₁,h₂,Finset.sum_add_distrib] at h
  rw [e₁,e₂,e₃,← h]
  ring

theorem bounds : len a z ≤ len P z ∧ len q z ≤ √2 * len P z ∧ len P z ≤ len q z + len a z :=
  of_square (len_nonneg _ _) (len_nonneg _ _) (len_nonneg _ _) (H.square hz)

/-- The same relations for the arrays of frame derivatives. -/
theorem d_bounds (B : Framed s) : len (B.d a) z ≤ len (B.d P) z ∧
    len (B.d q) z ≤ √2 * len (B.d P) z ∧ len (B.d P) z ≤ len (B.d q) z + len (B.d a) z := by
  refine of_square (len_nonneg _ _) (len_nonneg _ _) (len_nonneg _ _) ?_
  rw [len_d_sq,len_d_sq,len_d_sq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => (H.along B (B.e_smooth l.succ)).square hz

/-- Every entry is at most the length of the independent pairs. -/
theorem entry_le (i j : Fin 4) : |G i j z| ≤ len P z := by
  rcases lt_trichotomy i j with h | h | h
  · rw [← H.pair ⟨(i,j),h⟩ z hz]
    exact Fields.entry_le_len P _ z
  · subst h
    have h₀ : G i i z = 0 := by linarith [H.skew i i z hz]
    rw [h₀,abs_zero]
    exact len_nonneg _ _
  · rw [H.skew i j z hz,abs_neg,← H.pair ⟨(j,i),h⟩ z hz]
    exact Fields.entry_le_len P _ z

end SkewParts

namespace Framed

variable (B : Framed s)

/-- The temporal connection with the acceleration `a` and the ordered rotations `q`. -/
theorem skew_temporal : SkewParts s (B.conn 0) B.a B.q B.pairs₀ where
  smooth := B.conn_smooth 0
  skew i j _ hy := B.conn_skew hy 0 i j
  boost i _ hy := B.a_eq hy i
  rotation p y _ := by
    change _ = sign p.1.succ * B.A 0 y p.1.succ p.2.succ
    rw [sign_succ,one_mul]
    rfl
  pair _ _ _ := rfl

/-- The entries of one spatial connection matrix. -/
theorem skew_spatial (l : Fin 3) : SkewParts s (B.conn l.succ)
    (fun i y => -B.conn l.succ 0 i.succ y) (fun p => B.conn l.succ p.1.succ p.2.succ)
    fun p => B.pairs (l,p) where
  smooth := B.conn_smooth l.succ
  skew i j _ hy := B.conn_skew hy l.succ i j
  boost _ _ _ := rfl
  rotation _ _ _ := rfl
  pair _ _ _ := rfl

/-- The array `Y = TA₀` with the parts `Ta` and `Tq`. -/
theorem skew_rate : SkewParts s (fun i j y => fderivWithin ℝ (B.conn 0 i j) (slab s) y (B.T y))
    (B.dt B.a) (B.dt B.q) B.Y := B.skew_temporal.along B B.T_smooth

private theorem abs_sign (α : Fin 4) : |sign α| = 1 := by
  have h : |sign α| ^ 2 = 1 := by rw [sq_abs,pow_two,sign_mul]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h

theorem entry_sign (μ α β : Fin 4) (y : ChartPoint) :
    B.A μ y α β = sign α * B.conn μ α β y := by
  change _ = sign α * (sign α * B.A μ y α β)
  rw [← mul_assoc,sign_mul,one_mul]

private theorem pairs_part (l : Fin 3) (y : ChartPoint) :
    len (fun p => B.pairs (l,p)) y ≤ len B.pairs y :=
  arrayNorm_injective (φ := fun p : Pair => (l,p)) (fun _ _ h => congrArg Prod.snd h)
    fun p => B.pairs p y

private theorem deriv_part (l : Fin 3) (V : ChartPoint → ChartPoint) (y : ChartPoint) :
    len (fun p y => fderivWithin ℝ (B.pairs (l,p)) (slab s) y (V y)) y ≤
      len (fun p y => fderivWithin ℝ (B.pairs p) (slab s) y (V y)) y :=
  arrayNorm_injective (φ := fun p : Pair => (l,p)) (fun _ _ h => congrArg Prod.snd h)
    fun p => fderivWithin ℝ (B.pairs p) (slab s) y (V y)

/-- The values of the connection families and of their derivatives are at most the lengths of the
arrays of independent pairs. -/
theorem value_bounds (hz : z ∈ slab s) :
    (∀ h, |B.value .space h z| ≤ len B.pairs z) ∧ (∀ h, |B.value .time h z| ≤ len B.pairs₀ z) ∧
    (∀ h, |B.value (.T .space) h z| ≤ len (B.dt B.pairs) z) ∧
    (∀ h, |B.value (.d .space) h z| ≤ len (B.d B.pairs) z) ∧
    (∀ h, |B.value (.T .time) h z| ≤ len B.Y z) ∧
    (∀ h, |B.value (.d .time) h z| ≤ len (B.d B.pairs₀) z) ∧
    ∀ h, |B.value (.d (.T .time)) h z| ≤ len (B.d B.Y) z := by
  have hs {x : ℝ} (α : Fin 4) : |sign α * x| = |x| := by rw [abs_mul,abs_sign,one_mul]
  have hd (μ α β : Fin 4) (v : ChartPoint) :
      fderivWithin ℝ (fun y => B.A μ y α β) (slab s) z v =
        sign α * fderivWithin ℝ (B.conn μ α β) (slab s) z v :=
    B.deriv_scale (fun y _ => B.entry_sign μ α β y) (B.conn_smooth μ α β) hz v
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨l,α,β⟩ := h
    change |B.A l.succ z α β| ≤ _
    rw [B.entry_sign,hs]
    exact ((B.skew_spatial l).entry_le hz α β).trans (B.pairs_part l z)
  · obtain ⟨α,β⟩ := h
    change |B.A 0 z α β| ≤ _
    rw [B.entry_sign,hs]
    exact B.skew_temporal.entry_le hz α β
  · obtain ⟨l,α,β⟩ := h
    change |fderivWithin ℝ (fun y => B.A l.succ y α β) (slab s) z (B.T z)| ≤ _
    rw [hd,hs]
    exact (((B.skew_spatial l).along B B.T_smooth).entry_le hz α β).trans (B.deriv_part l B.T z)
  · obtain ⟨m,l,α,β⟩ := h
    change |fderivWithin ℝ (fun y => B.A l.succ y α β) (slab s) z (B.e m.succ z)| ≤ _
    rw [hd,hs]
    exact ((((B.skew_spatial l).along B (B.e_smooth m.succ)).entry_le hz α β).trans
      (B.deriv_part l (B.e m.succ) z)).trans (len_direction_le B.toFields B.pairs m z)
  · obtain ⟨α,β⟩ := h
    change |fderivWithin ℝ (fun y => B.A 0 y α β) (slab s) z (B.T z)| ≤ _
    rw [hd,hs]
    exact B.skew_rate.entry_le hz α β
  · obtain ⟨m,α,β⟩ := h
    change |fderivWithin ℝ (fun y => B.A 0 y α β) (slab s) z (B.e m.succ z)| ≤ _
    rw [hd,hs]
    exact ((B.skew_temporal.along B (B.e_smooth m.succ)).entry_le hz α β).trans
      (len_direction_le B.toFields B.pairs₀ m z)
  · obtain ⟨m,α,β⟩ := h
    change |fderivWithin ℝ (fun y => fderivWithin ℝ (fun y => B.A 0 y α β) (slab s) y (B.T y))
      (slab s) z (B.e m.succ z)| ≤ _
    rw [B.deriv_scale (c := sign α) (fun y hy => B.deriv_scale
      (fun y _ => B.entry_sign 0 α β y) (B.conn_smooth 0 α β) hy (B.T y))
        (B.skew_rate.smooth α β) hz,hs]
    exact ((B.skew_rate.along B (B.e_smooth m.succ)).entry_le hz α β).trans
      (len_direction_le B.toFields B.Y m z)

end Framed

end Curvature.Optical.Lapse
