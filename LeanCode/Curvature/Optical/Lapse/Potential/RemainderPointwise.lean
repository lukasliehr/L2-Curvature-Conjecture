import Curvature.Connection.Temporal.Improvement.Source
import Curvature.Optical.Lapse.Potential.RemainderSource
import Curvature.ProductSlab.Sources.Entries

/-!
# Pointwise bounds for the curl remainder

For `st:a20-reference-potential:remainder`. A mixed connection or potential entry, including each
derivative, is up to sign an independent lowered entry or zero. With `X = (A,dB)` and
`Y = c (|𝐑| + 2|dA| + |d²B| + |A|²)` every product in the source is at most `|X| Y`, hence
`|Δ_g E₀| ≤ |X| Y`. Each ordered pair of distinct spatial indices occurs in one output of the
alternating curl, so `|E₀| ≤ |A| + √2 |dB|` and `|dE₀| ≤ |dA| + √2 |d²B|`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Mat lower sign)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_reindex)
open Framed (len len_nonneg)
open Harmonic (X laplacian)
open Recovery (joined tensorField)
open Strategy (Pair)
open WeylArray (epsilon)

theorem abs_sign (α : Fin 4) : |sign α| = 1 := by
  have h := Connection.sign_mul α
  rcases mul_self_eq_one_iff.mp h with h | h <;> rw [h] <;> simp

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) {z : ChartPoint}

/-! ### The entries -/

/-- The parts of one matrix of the potential. -/
theorem skew_potential (l : Fin 3) : SkewParts S (fun i j z => D.B l z i j)
    (fun i z => -D.B l z 0 i.succ) (fun p z => D.B l z p.1.succ p.2.succ)
    fun p => D.potentials (l,p) where
  smooth := D.smooth_B l
  skew i j y hy := D.skew l y hy i j
  boost _ _ _ := rfl
  rotation _ _ _ := rfl
  pair _ _ _ := rfl

theorem gradient_entry (hz : z ∈ slab S) (p l : Fin 3) (α β : Fin 4) :
    |D.ds (fun y => D.mixedPotential l y α β) p z| ≤ len (D.d D.potentials) z := by
  have h₁ : D.ds (fun y => D.mixedPotential l y α β) p z =
      sign α * D.ds (fun y => D.B l y α β) p z := D.ds_const_mul (D.smooth_B l α β) hz (sign α) p
  rw [h₁, abs_mul, abs_sign, one_mul]
  refine (((D.skew_potential l).along D.toFramed (D.e_smooth p.succ)).entry_le hz α β).trans ?_
  exact arrayNorm_injective (φ := fun k : Pair => (p,l,k)) (fun a b h => by simpa using h)
    fun a => D.d D.potentials a z

theorem second_entry (hz : z ∈ slab S) (q p l : Fin 3) (α β : Fin 4) :
    |D.ds (D.ds (fun y => D.mixedPotential l y α β) p) q z| ≤
      len (D.d (D.d D.potentials)) z := by
  have h₁ : D.ds (D.ds (fun y => D.mixedPotential l y α β) p) q z =
      sign α * D.ds (D.ds (fun y => D.B l y α β) p) q z :=
    (D.ds_congr hz (fun y hy => D.ds_const_mul (D.smooth_B l α β) hy (sign α) p) q).trans
      (D.ds_const_mul (D.ds_smooth (D.smooth_B l α β) p) hz (sign α) q)
  rw [h₁, abs_mul, abs_sign, one_mul]
  refine ((((D.skew_potential l).along D.toFramed (D.e_smooth p.succ)).along D.toFramed
    (D.e_smooth q.succ)).entry_le hz α β).trans ?_
  exact arrayNorm_injective (φ := fun k : Pair => (q,p,l,k)) (fun a b h => by simpa using h)
    fun a => D.d (D.d D.potentials) a z

theorem curvature_entry (hz : z ∈ slab S) (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    |D.F a z| ≤ len D.R z := by
  rw [D.F_eq hz, abs_mul, abs_sign, one_mul]
  exact Strategy.entry_le_norm (fun a => D.R a z) a

/-! ### The source -/

/-- The factor `X = (A,dB)`. -/
def firstFactor : (Fin 3 × Pair) ⊕ (Fin 3 × Fin 3 × Pair) → ChartPoint → ℝ :=
  Sum.elim D.pairs (D.d D.potentials)

/-- The sum `|𝐑| + 2|dA| + |d²B| + |A|²` in the factor `Y`. -/
def secondFactor (z : ChartPoint) : ℝ :=
  len D.R z + 2 * len (D.d D.pairs) z + len (D.d (D.d D.potentials)) z + len D.pairs z ^ 2

theorem secondFactor_nonneg (z : ChartPoint) : 0 ≤ D.secondFactor z := by
  have h₁ := len_nonneg D.R z
  have h₂ := len_nonneg (D.d D.pairs) z
  have h₃ := len_nonneg (D.d (D.d D.potentials)) z
  have h₄ := sq_nonneg (len D.pairs z)
  unfold secondFactor
  linarith

theorem first_le (z : ChartPoint) :
    len D.pairs z ≤ len D.firstFactor z ∧ len (D.d D.potentials) z ≤ len D.firstFactor z :=
  ⟨arrayNorm_injective (φ := Sum.inl) Sum.inl_injective fun a => D.firstFactor a z,
    arrayNorm_injective (φ := Sum.inr) Sum.inr_injective fun a => D.firstFactor a z⟩

private theorem mul_le {x y a b X Y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) (ha : a ≤ X) (hb : b ≤ Y) :
    |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul (hx.trans ha) (hy.trans hb) (abs_nonneg _)
    ((abs_nonneg _).trans (hx.trans ha))

/-- Every product of the five types is at most `|X| Y`. -/
theorem products_le (hz : z ∈ slab S) (b) :
    |Recovery.SpatialSource.sourceProducts (D.sourceValues D.mixedPotential z) b| ≤
      len D.firstFactor z * D.secondFactor z := by
  have h₁ := len_nonneg D.R z
  have h₂ := len_nonneg (D.d D.pairs) z
  have h₃ := len_nonneg (D.d (D.d D.potentials)) z
  have h₄ := sq_nonneg (len D.pairs z)
  obtain ⟨hX, hX'⟩ := D.first_le z
  have hA (a) : |(D.sourceValues D.mixedPotential z).A a| ≤ len D.pairs z :=
    (D.value_bounds hz).1 a
  have hdA (a) : |(D.sourceValues D.mixedPotential z).dA a| ≤ len (D.d D.pairs) z :=
    (D.value_bounds hz).2.2.2.1 a
  have hR (a) : |(D.sourceValues D.mixedPotential z).R a| ≤ len D.R z := D.curvature_entry hz _
  have hdB (a) : |(D.sourceValues D.mixedPotential z).dB a| ≤ len (D.d D.potentials) z :=
    D.gradient_entry hz _ _ _ _
  have hddB (a) : |(D.sourceValues D.mixedPotential z).ddB a| ≤ len (D.d (D.d D.potentials)) z :=
    D.second_entry hz _ _ _ _ _
  have hY₁ : len D.R z ≤ D.secondFactor z := by unfold secondFactor; linarith
  have hY₂ : len (D.d D.pairs) z ≤ D.secondFactor z := by unfold secondFactor; linarith
  have hY₃ : len (D.d (D.d D.potentials)) z ≤ D.secondFactor z := by unfold secondFactor; linarith
  have hY₄ : len D.pairs z ^ 2 ≤ D.secondFactor z := by unfold secondFactor; linarith
  obtain ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨⟨a, a'⟩, b⟩ | ⟨a, b⟩ := b
  · rw [mul_comm]
    exact mul_le (hR a) (hdB b) hY₁ hX'
  · rw [mul_comm]
    exact mul_le (hdA a) (hdB b) hY₂ hX'
  · exact mul_le (hA a) (hddB b) hX hY₃
  · rw [mul_comm]
    refine mul_le (a := len D.pairs z ^ 2) ?_ (hdB b) hY₄ hX'
    rw [sq]
    exact mul_le (hA a) (hA a') le_rfl le_rfl
  · exact mul_le (hA a) (hdA b) hX hY₂

end PotentialData

private theorem linear_products {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (v : κ → ℝ) (q : ℝ), 0 ≤ q →
      (∀ b, |v b| ≤ q) → arrayNorm (Φ v) ≤ c * q := by
  obtain ⟨K, hK, hL⟩ := Recovery.linear_length Φ
  have hn : 0 ≤ K * Fintype.card κ := mul_nonneg hK (Nat.cast_nonneg _)
  refine ⟨K * Fintype.card κ + 1, le_add_of_nonneg_left hn, fun v q hq hv => ?_⟩
  have h : arrayNorm v ≤ Fintype.card κ * q := (Strategy.norm_le_sum v).trans
    ((Finset.sum_le_sum fun b _ => hv b).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  calc arrayNorm (Φ v) ≤ K * (Fintype.card κ * q) := (hL v).trans (mul_le_mul_of_nonneg_left h hK)
    _ ≤ (K * Fintype.card κ + 1) * q := by linarith

/-- The pointwise bound `|Δ_g E₀| ≤ |X| Y` with a numerical constant in `Y`. -/
theorem remainder_source : ∃ c : ℝ, 1 ≤ c ∧ ∀ {P : PotentialParameters} {S m : ℝ}
    (D : PotentialData P S m), ∀ z ∈ slab S, len (fun a => D.lap (D.remainder a)) z ≤
      len D.firstFactor z * (c * D.secondFactor z) := by
  obtain ⟨Φ, hΦ⟩ := Recovery.SpatialSource.Values.exists_source
  obtain ⟨c, hc, h⟩ := linear_products Φ
  refine ⟨c, hc, fun {P S m} D z hz => ?_⟩
  have h₁ := h _ _ (mul_nonneg (len_nonneg D.firstFactor z) (D.secondFactor_nonneg z))
    (D.products_le hz)
  rw [← hΦ] at h₁
  refine le_trans ?_ (h₁.trans_eq (by ring))
  refine le_trans (arrayNorm_mono fun a => le_of_eq ?_) (arrayNorm_injective
    (φ := fun a : Fin 3 × Pair => (a.1,a.2.val.1,a.2.val.2)) (fun a b h => ?_)
      fun a => Recovery.SpatialSource.Values.source a (D.sourceValues D.mixedPotential z))
  · have h₂ := D.laplacian_curlError hz.1 z.2 a.1 a.2.val.1 a.2.val.2
    rw [D.lap_leaf (D.curlError_smooth _ _ _) hz.1] at h₂
    refine (congrArg abs h₂).trans ?_
    rw [abs_mul, abs_sign, one_mul]
    rfl
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Subtype.ext (Prod.ext h.2.1 h.2.2))

/-- The gradient of the alternating curl is the alternating curl of the gradient. -/
theorem Framed.curl_gradient {s : ℝ} (G : Framed s) {κ : Type*} [Fintype κ]
    {W : Fin 3 × Fin 3 × κ → ChartPoint → ℝ} (hW : ∀ p, ContDiffOn ℝ ∞ (W p) (slab s))
    {z : ChartPoint} (hz : z ∈ slab s) : len (G.d (curlArray W)) z ≤ √2 * len (G.d W) z := by
  have h (p : Fin 3) (a : Fin 3 × κ) : G.ds (curlArray W a) p z =
      curlArray (fun b => G.ds (W b) p) a z := by
    refine (G.ds_sum (fun j => ContDiffOn.sum fun l _ => contDiffOn_const.mul (hW _)) hz
      p).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (G.ds_sum (fun l => contDiffOn_const.mul (hW _)) hz p).trans
      (Finset.sum_congr rfl fun l _ => ?_)
    exact G.ds_const_mul (hW _) hz _ p
  have h₁ : len (G.d (curlArray W)) z =
      arrayNorm fun p => len (curlArray fun b => G.ds (W b) p) z :=
    (ProductSlab.ProductSource.arrayNorm_prod _).trans (congrArg arrayNorm (funext fun p =>
      congrArg arrayNorm (funext fun a => h p a)))
  have h₂ : len (G.d W) z = arrayNorm fun p => len (fun b => G.ds (W b) p) z :=
    ProductSlab.ProductSource.arrayNorm_prod _
  rw [h₁, h₂]
  refine (arrayNorm_mono (Q := fun p => √2 * len (fun b => G.ds (W b) p) z) fun p => ?_).trans_eq
    ((arrayNorm_smul _ _).trans (by rw [abs_of_nonneg (Real.sqrt_nonneg 2)]))
  rw [abs_of_nonneg (len_nonneg _ _), abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
    (len_nonneg _ _))]
  exact curlArray_len _ z

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) {z : ChartPoint}

/-! ### The curl -/

/-- `|E₀| ≤ |A| + √2 |dB|` -/
theorem remainder_len (z : ChartPoint) :
    len D.remainder z ≤ len D.pairs z + √2 * len (D.d D.potentials) z :=
  (arrayNorm_two (fun a => D.pairs a z) fun a => curlArray (D.d D.potentials) a z).trans
    (add_le_add_right (curlArray_len (D.d D.potentials) z) _)

/-- `|dE₀| ≤ |dA| + √2 |d²B|` -/
theorem remainder_gradient (hz : z ∈ slab S) : len (D.d D.remainder) z ≤
    len (D.d D.pairs) z + √2 * len (D.d (D.d D.potentials)) z := by
  have hU := D.d_smooth D.potentials_smooth
  refine le_trans (le_of_eq ?_) ((arrayNorm_two (fun a => D.d D.pairs a z)
    fun a => D.d (curlArray (D.d D.potentials)) a z).trans
      (add_le_add_right (D.curl_gradient hU hz) _))
  exact congrArg arrayNorm (funext fun a =>
    D.ds_sub (D.pairs_smooth a.2) (curlArray_smooth hU a.2) hz a.1)

end PotentialData

end Curvature.Optical.Lapse
