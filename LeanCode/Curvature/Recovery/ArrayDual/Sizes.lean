import Curvature.ProductSlab.Sources.MixedRules
import Curvature.Recovery.ArrayDual.Data

/-!
# Connection and lapse sizes in the curl estimates

Lemma `st:fd171-2:sizes`. The gradient Sobolev inequality of a leaf bounds `A` and `A₀` in
`L^∞_t L^6` by `C_S m`, and interpolation with the bounds in `L^2` and `L^4` gives the intermediate
exponents. The second form is a signed subarray of `A`. The pointwise bound `|a| ≤ 2|dn|` and the
two bounds of `dn` give all exponents of `a`, and `da` is a signed subarray of `dA₀`. The constant
is `C = 2 C_S`, which depends only on `Λ`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (sign sign_mul)
open DivCurl (arrayNorm)
open Framed (len len_nonneg)
open GlobalChart (sobolevFactor)
open ReferenceLapse (one_le_sobolev)
open Strategy (Pair)

variable {Λ L S m s t : ℝ} {z : ChartPoint}

section Subarrays

variable (B : Framed s) (hz : z ∈ slab s)
include hz

/-- The second form consists of signed boost entries of the connection. -/
theorem Framed.second_le_pairs : len B.secondArray z ≤ len B.pairs z := by
  let φ : Fin 3 × Fin 3 → Fin 3 × Pair := fun p => (p.1,⟨(0,p.2.succ),p.2.succ_pos⟩)
  have hφ : Function.Injective φ := fun p q h => by
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    have h₃ : p.2.succ = q.2.succ := congrArg (fun a : Pair => a.val.2) h₂
    exact Prod.ext h₁ (Fin.succ_injective _ h₃)
  refine le_of_eq_of_le (congrArg arrayNorm (funext fun p => ?_))
    (arrayNorm_injective hφ fun a => B.pairs a z)
  change B.kk p.1 p.2 z = sign 0 * B.A p.1.succ z 0 p.2.succ
  rw [B.kk_eq hz]
  simp [sign]

/-- The derivatives of the acceleration are signed entries of `dA₀`. -/
theorem Framed.d_acceleration_le : len (B.d B.a) z ≤ len (B.d B.pairs₀) z := by
  let φ : Fin 3 × Fin 3 → Fin 3 × Pair := fun p => (p.1,⟨(0,p.2.succ),p.2.succ_pos⟩)
  have hφ : Function.Injective φ := fun p q h => by
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    have h₃ : p.2.succ = q.2.succ := congrArg (fun a : Pair => a.val.2) h₂
    exact Prod.ext h₁ (Fin.succ_injective _ h₃)
  have h (p : Fin 3 × Fin 3) : B.d B.a p z = -B.d B.pairs₀ (φ p) z := by
    have he := B.ds_congr hz (f := B.a p.2) (h := fun y => -B.pairs₀ (φ p).2 y)
      (fun y hy => B.a_pair hy p.2) p.1
    exact he.trans (B.ds_neg (B.pairs₀_smooth _) hz p.1)
  calc len (B.d B.a) z = arrayNorm fun p => -B.d B.pairs₀ (φ p) z := congrArg arrayNorm (funext h)
    _ = arrayNorm fun p => B.d B.pairs₀ (φ p) z := arrayNorm_neg _
    _ ≤ _ := arrayNorm_injective hφ fun a => B.d B.pairs₀ a z

omit hz in
/-- The length of `(A,A₀)` is at most the sum of the two lengths. -/
theorem Framed.AA_le : len B.AA z ≤ len B.pairs z + len B.pairs₀ z := by
  have h : len B.AA z ^ 2 = len B.pairs z ^ 2 + len B.pairs₀ z ^ 2 := by
    simp only [len,DivCurl.arrayNorm_sq]
    exact Fintype.sum_sum_type _
  exact abs_le_of_sq_le_sq' (by nlinarith [len_nonneg B.pairs z,len_nonneg B.pairs₀ z])
    (add_nonneg (len_nonneg _ _) (len_nonneg _ _)) |>.2

theorem Framed.acceleration_le_gradient (hn : 1/2 ≤ B.n z) :
    len B.a z ≤ 2 * len (B.ds B.n) z := by
  have h : len B.a z = len B.aa z := congrArg arrayNorm (funext fun i => B.log_lapse hz i)
  rw [h]
  exact B.aa_le hz hn

end Subarrays

namespace LowForcingData

variable (D : LowForcingData Λ L S m)

/-- A leaf bound at the exponent 6 from the bound of the derivatives. -/
theorem six_le {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S)) (h₀ : D.mixed ⊤ 2 U < ⊤ ∨ D.mixed ⊤ 4 U < ⊤)
    (hd : D.mixed ⊤ 2 (D.d U) ≤ ENNReal.ofReal m) :
    D.mixed ⊤ 6 U ≤ ENNReal.ofReal (sobolevFactor Λ * m) := by
  have H := D.toFramed.metricFamily
  refine Fields.mixed_top_of_leaf fun t ht => ?_
  have hf : D.leafNorm t 2 U < ⊤ ∨ D.leafNorm t 4 U < ⊤ :=
    h₀.imp (fun h => (H.leafSize_le (fun i => (hU i).continuousOn) one_le_two ht).trans_lt h)
      fun h => (H.leafSize_le (fun i => (hU i).continuousOn) (by norm_num) ht).trans_lt h
  refine (D.array_sobolev hU ht D.one_le_Λ (fun x v => D.comparison (t,x) ⟨ht,mem_univ x⟩ v)
    hf).trans ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ sobolevFactor Λ from
    zero_le_one.trans (one_le_sobolev D.one_le_Λ))]
  refine mul_le_mul_right ((H.leafSize_le (fun i => ?_) one_le_two ht).trans hd) _
  exact (D.ds_smooth (hU i.2) i.1).continuousOn

include D in
theorem size_le_factor : m ≤ sobolevFactor Λ * m :=
  le_mul_of_one_le_left D.size.le (one_le_sobolev D.one_le_Λ)

theorem pairs_bound {p : ℝ≥0∞} (hp : p ∈ Icc (2:ℝ≥0∞) 6) :
    D.mixed ⊤ p D.pairs ≤ ENNReal.ofReal (sobolevFactor Λ * m) := by
  have h := split_le D.spatial
  exact D.toFramed.metricFamily.mixed_between (fun i => (D.pairs_smooth i).continuousOn) one_le_two
    hp.1 hp.2 (h.1.trans (ENNReal.ofReal_le_ofReal D.size_le_factor))
      (D.six_le D.pairs_smooth (.inl (h.1.trans_lt ENNReal.ofReal_lt_top)) h.2)

theorem second_bound {p : ℝ≥0∞} (hp : p ∈ Icc (2:ℝ≥0∞) 6) :
    D.mixed ⊤ p D.secondArray ≤ ENNReal.ofReal (sobolevFactor Λ * m) :=
  (Fields.mixed_mono fun _ hy => D.second_le_pairs hy).trans (D.pairs_bound hp)

theorem temporal_bound {p : ℝ≥0∞} (hp : p ∈ Icc (4:ℝ≥0∞) 6) :
    D.mixed ⊤ p D.pairs₀ ≤ ENNReal.ofReal (sobolevFactor Λ * m) := by
  have h := D.temporal_bounds
  exact D.toFramed.metricFamily.mixed_between (fun i => (D.pairs₀_smooth i).continuousOn)
    (by norm_num) hp.1 hp.2 (h.four.trans (ENNReal.ofReal_le_ofReal D.size_le_factor))
      (D.six_le D.pairs₀_smooth (.inr (h.four.trans_lt ENNReal.ofReal_lt_top)) h.d_two)

theorem connection_bound {p : ℝ≥0∞} (hp : p ∈ Icc (4:ℝ≥0∞) 6) :
    D.mixed ⊤ p D.AA ≤ ENNReal.ofReal (2 * sobolevFactor Λ * m) := by
  have hc : 0 ≤ sobolevFactor Λ * m := D.size.le.trans D.size_le_factor
  have h := D.toFramed.metricFamily.mixed_pair (W := D.AA) (U := D.pairs) (V := D.pairs₀)
    (z := p) (h := ⊤) (fun i => (D.pairs_smooth i).continuousOn)
    (fun i => (D.pairs₀_smooth i).continuousOn) zero_le_one zero_le_one
    ((by norm_num : (1:ℝ≥0∞) ≤ 4).trans hp.1) le_top fun y _ => by
      rw [one_mul,one_mul]
      exact D.AA_le
  rw [ENNReal.ofReal_one,one_mul,one_mul] at h
  refine h.trans ((add_le_add (D.pairs_bound ⟨(by norm_num : (2:ℝ≥0∞) ≤ 4).trans hp.1,hp.2⟩)
    (D.temporal_bound hp)).trans_eq ?_)
  rw [← ENNReal.ofReal_add hc hc]
  ring_nf

theorem acceleration_bound {p : ℝ≥0∞} (hp : 2 ≤ p) :
    D.mixed ⊤ p D.a ≤ ENNReal.ofReal (2*L*m) := by
  have H := D.toFramed.metricFamily
  have hs := D.scale_nonneg
  have hl (y : ChartPoint) (hy : y ∈ slab S) : len D.a y ≤ 2 * len (D.ds D.n) y :=
    D.acceleration_le_gradient hy (D.lapse y hy).1
  have ha (i : Fin 3) : ContinuousOn (D.a i) (slab S) := (D.a_smooth i).continuousOn
  refine H.mixed_between ha one_le_two hp le_top ?_ ?_
  · refine (H.mixed_scale (.of_continuous fun i => (D.ds_smooth D.lapse_smooth i).continuousOn)
      two_pos.le ENNReal.top_ne_zero hl).trans ?_
    refine (mul_le_mul_right D.lapse_bounds.gradient _).trans_eq ?_
    rw [← ENNReal.ofReal_mul two_pos.le,mul_assoc]
  · refine Fields.mixed_top_of_leaf fun t ht => ?_
    rw [H.leafSize_top ha ht]
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    have h := D.lapse_bounds.sup (t,x) ⟨ht,mem_univ x⟩
    linarith [hl (t,x) ⟨ht,mem_univ x⟩]

theorem d_acceleration_bound : D.mixed ⊤ 3 (D.d D.a) ≤ ENNReal.ofReal m :=
  (Fields.mixed_mono fun _ hy => D.d_acceleration_le hy).trans D.temporal_bounds.d_three

end LowForcingData

/-- **Lemma** `st:fd171-2:sizes`. The array `(A,A₀)` is `AA`, and `a = d log n`. -/
theorem forcing_sizes (hΛ : 1 ≤ Λ) (L : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S m : ℝ} (D : LowForcingData Λ L S m),
      (∀ p ∈ Icc (2:ℝ≥0∞) 6,
        D.mixed ⊤ p D.pairs + D.mixed ⊤ p D.secondArray ≤ ENNReal.ofReal (C*m)) ∧
      (∀ p ∈ Icc (4:ℝ≥0∞) 6, D.mixed ⊤ p D.AA ≤ ENNReal.ofReal (C*m)) ∧
      (∀ p ∈ Icc (2:ℝ≥0∞) ⊤, D.mixed ⊤ p D.a ≤ ENNReal.ofReal (2*L*m)) ∧
      D.mixed ⊤ 3 (D.d D.a) ≤ ENNReal.ofReal m := by
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev hΛ
  refine ⟨2 * sobolevFactor Λ,by linarith,fun D => ⟨fun p hp => ?_,
    fun p hp => D.connection_bound hp,fun p hp => D.acceleration_bound hp.1,
    D.d_acceleration_bound⟩⟩
  have hc := D.size.le.trans D.size_le_factor
  refine (add_le_add (D.pairs_bound hp) (D.second_bound hp)).trans_eq ?_
  rw [← ENNReal.ofReal_add hc hc]
  ring_nf

end Curvature.Optical.Lapse
