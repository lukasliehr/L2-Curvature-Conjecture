import Curvature.Recovery.Entry.DualBound
import Curvature.Recovery.Entry.Traces

/-!
# The two ordered principal contractions

Lemma `st:fd171-2:principal`. For `(P,v) = (k,Tu)` and `(E,u)` the components `Z_i = ∑ P_ij d_j v`
are entries of the contractions `X` and `Y` of the scalar datum. The product rule gives
`∑ P_ij d_i d_j v = ∑ d_i Z_i - ∑ (∑ d_i P_ij) d_j v`. The first sum has the dual bound of a frame
derivative. The traces in the second sum are fixed combinations of `A A` and of `A dA`, and the
Hölder exponents are `(6,6,2)` and `(6,2,6)`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Family)
open Connection.Family
open Framed (len)
open GlobalChart (sobolevFactor)
open ReferenceLapse (one_le_sobolev)

variable {Λ L S m U b : ℝ}

/-- Reciprocal exponents add up when the real exponents do. -/
theorem reciprocal_add {a b c : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a.toReal⁻¹ + b.toReal⁻¹ = c.toReal⁻¹) : a⁻¹ + b⁻¹ = c⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr
    ⟨ENNReal.inv_ne_top.mpr ha,ENNReal.inv_ne_top.mpr hb⟩) (ENNReal.inv_ne_top.mpr hc)).mp ?_
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr ha) (ENNReal.inv_ne_top.mpr hb),
    ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_inv,h]

theorem recip_top : (⊤:ℝ≥0∞)⁻¹ + ⊤⁻¹ = ⊤⁻¹ := by simp

theorem one_le_six_fifths : (1:ℝ≥0∞) ≤ 6/5 := by
  rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
  norm_num

namespace LowForcingData

variable (D : LowForcingData Λ L S m)

/-- The product rule for a contraction with two frame derivatives. -/
theorem contraction_bound {S₀ : Family} {p₁ p₂ : ℝ≥0∞} {a e g : ℝ}
    {P : Fin 3 → Fin 3 → ChartPoint → ℝ} {v : ChartPoint → ℝ}
    (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) (slab S)) (hv : ContDiffOn ℝ ∞ v (slab S))
    (hZ : ∀ i, MixedBound D.toFields 2 2 (fun z => ∑ j, P i j z * D.ds v j z) g)
    {c : Fin 3 → S₀.Index → ℝ}
    (ht : ∀ z ∈ slab S, ∀ j, ∑ i, D.ds (P i j) i z = ∑ h, c j h * D.value S₀ h z)
    (hF : FamilyBound D.toFields S₀ ⊤ p₁ a) (hd : ∀ j, MixedBound D.toFields ⊤ p₂ (D.ds v j) e)
    (hp : p₁⁻¹ + p₂⁻¹ = (6/5:ℝ≥0∞)⁻¹) (h₁ : 1 ≤ p₁) :
    DualBound D.toFields (fun z => ∑ i, ∑ j, P i j z * D.ds (D.ds v j) i z)
      (3 * ((1 + √3 * sobolevFactor Λ ^ 3) * g) +
        sobolevFactor Λ ^ 2 * ∑ j, (∑ h, |c j h|) * a * e) := by
  have hB := D.metricFamily
  have hs (j : Fin 3) := D.ds_smooth hv j
  have hZs (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => ∑ j, P i j z * D.ds v j z) (slab S) :=
    .sum fun j _ => (hP i j).mul (hs j)
  have h₂ := DualBound.sum hB fun i => D.dual_frame (hZs i) (hZ i) i
  have hq : MixedBound D.toFields ⊤ (6/5)
      (fun z => ∑ j, (∑ h, c j h * D.value S₀ h z) * D.ds v j z) (∑ j, (∑ h, |c j h|) * a * e) :=
    .sum hB (fun j => (hF.combination hB h₁ le_top (c j)).mul hB (hd j) hp recip_top
      ENNReal.top_ne_zero ENNReal.top_ne_zero) one_le_six_fifths le_top
  have hqs : ContDiffOn ℝ ∞ (fun z => ∑ j, (∑ h, c j h * D.value S₀ h z) * D.ds v j z) (slab S) :=
    .sum fun j _ => (ContDiffOn.sum fun h _ =>
      contDiffOn_const.mul (D.value_smooth S₀ h)).mul (hs j)
  have h := h₂.sub hB (D.dual_source hqs (hq.two_top D.time))
  refine (h.congr fun z hz => ?_).weaken (by simp)
  have hi (i : Fin 3) : D.ds (fun z => ∑ j, P i j z * D.ds v j z) i z =
      ∑ j, D.ds (P i j) i z * D.ds v j z + ∑ j, P i j z * D.ds (D.ds v j) i z := by
    rw [D.ds_sum (fun j => (hP i j).mul (hs j)) hz,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => D.ds_mul (hP i j) (hs j) hz i
  have hc : ∑ i, ∑ j, D.ds (P i j) i z * D.ds v j z =
      ∑ j, (∑ h, c j h * D.value S₀ h z) * D.ds v j z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← ht z hz j,Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => hi i,Finset.sum_add_distrib,hc]
  ring

end LowForcingData

namespace ScalarEntry

variable {D : LowForcingData Λ L S m} {u : ChartPoint → ℝ} (H : ScalarEntry D U b u)
include H

/-- The components of `k` with `dTu` are the entries `X_{0;0i}`. -/
theorem second_component (i : Fin 3) : MixedBound D.toFields 2 2
    (fun z => ∑ j, D.kk i j z * D.ds (D.dT u) j z) (√2*b) := by
  have hX := D.bulk_mixed (fun a => (D.contractionX_smooth H.smooth a).continuousOn) H.potential
  refine .of_len (continuousOn_finsetSum _ fun j _ => (D.kk_smooth i j).continuousOn.mul
    (D.ds_smooth (D.dT_smooth H.smooth) j).continuousOn)
    (mul_nonneg (Real.sqrt_nonneg 2) H.size_nonneg) hX fun z hz => ?_
  refine le_of_eq_of_le ?_ (Fields.entry_le_len (D.contractionX u)
    (0,⟨(0,i.succ),Fin.succ_pos i⟩) z)
  refine congrArg abs (Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) ?_ ?_)
  · rw [D.second_symm D.maximal hz,D.kk_eq hz]
    change _ = Connection.sign 0 * _
    rw [Connection.sign_zero,neg_one_mul]
  · exact (D.ds_congr hz (fun y hy => D.along_zero hy u) j).symm

theorem electric_component (i : Fin 3) : MixedBound D.toFields 2 2
    (fun z => ∑ j : Fin 3, D.R (i.succ,0,j.succ,0) z * D.ds u j z) (√2*b) :=
  .entry (U := D.contractionY u) (fun i => (D.contractionY_smooth H.smooth i).continuousOn)
    (mul_nonneg (Real.sqrt_nonneg 2) H.size_nonneg)
    (D.bulk_mixed (fun i => (D.contractionY_smooth H.smooth i).continuousOn)
      H.electric_components) i

end ScalarEntry

/-- **Lemma** `st:fd171-2:principal`. -/
theorem principal_contractions (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) (hU : 1 ≤ U) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S m b : ℝ} (D : LowForcingData Λ L S m) {u : ChartPoint → ℝ}, ScalarEntry D U b u →
      D.mixedDual (fun z => ∑ i, ∑ j, D.kk i j z * D.ds (D.ds (D.dT u) j) i z) +
        D.mixedDual (fun z => ∑ i : Fin 3, ∑ j : Fin 3,
          D.R (i.succ,0,j.succ,0) z * D.ds (D.ds u j) i z) ≤ ENNReal.ofReal (C*b) := by
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev hΛ
  obtain ⟨c,c',hc⟩ := Framed.trace_lists
  set F : ℝ := 2*L + sobolevFactor Λ with hFd
  have hF : 1 ≤ F := by linarith
  set K : ℝ := ∑ j, ∑ h, |c j h|
  set K' : ℝ := ∑ j, ∑ h, |c' j h|
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun h _ => abs_nonneg _
  have hK' : 0 ≤ K' := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun h _ => abs_nonneg _
  set W : ℝ := 3 * ((1 + √3 * sobolevFactor Λ ^ 3) * √2)
  have hW : 0 ≤ W := by positivity
  refine ⟨1 + 2*W + sobolevFactor Λ ^ 2 * ((K + K') * (F^2*U)),?_,fun {S m b} D {u} H => ?_⟩
  · have h : 0 ≤ sobolevFactor Λ ^ 2 * ((K + K') * (F^2*U)) := by positivity
    linarith
  · have hm : 0 < m := D.size
    have hb := H.size_nonneg
    have HF : D.toFramed.CurlFactors (F*m) := D.curl_factors
    have hB := D.metricFamily
    have hUm : 0 ≤ U*m := by positivity
    have hv := D.dT_smooth H.smooth
    have h₂ := D.contraction_bound (S₀ := space * space) (p₁ := 3) (p₂ := 2) D.kk_smooth hv
      H.second_component (fun z hz j => (hc D.toFramed D.maximal D.vacuum z hz j).1)
      ((HF.space 6 ⟨by norm_num,le_rfl⟩).prod hB (HF.space 6 ⟨by norm_num,le_rfl⟩)
        (reciprocal_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)) recip_top
        ENNReal.top_ne_zero ENNReal.top_ne_zero)
      (fun j => .entry (fun j => (D.ds_smooth hv j).continuousOn) hUm H.bounds.gradient_time j)
      (reciprocal_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have h₃ := D.contraction_bound (S₀ := space * space.d) (p₁ := 3/2) (p₂ := 6)
      (fun i j => D.R_smooth _) H.smooth H.electric_component
      (fun z hz j => (hc D.toFramed D.maximal D.vacuum z hz j).2)
      ((HF.space 6 ⟨by norm_num,le_rfl⟩).prod hB HF.space_d
        (reciprocal_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)) recip_top
        ENNReal.top_ne_zero ENNReal.top_ne_zero)
      (fun j => .entry (fun j => (D.ds_smooth H.smooth j).continuousOn) hUm
        H.bounds.gradient_six j)
      (reciprocal_add (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]; norm_num)
    refine (add_le_add h₂.le h₃.le).trans ?_
    rw [← ENNReal.ofReal_add h₂.nonneg h₃.nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs (e : Fin 3 → ℝ) : ∑ j, e j * (F*m*(F*m)) * (U*m) = (∑ j, e j) * (F^2*U) * m^3 := by
      rw [Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs,hs]
    have hm₃ : m^3 ≤ b := (pow_le_pow_of_le_one hm.le D.small (by norm_num)).trans H.size_le
    have h₄ : sobolevFactor Λ ^ 2 * ((K + K') * (F^2*U)) * m^3 ≤
        sobolevFactor Λ ^ 2 * ((K + K') * (F^2*U)) * b :=
      mul_le_mul_of_nonneg_left hm₃ (by positivity)
    change 3 * ((1 + √3 * sobolevFactor Λ ^ 3) * (√2*b)) +
      sobolevFactor Λ ^ 2 * (K * (F^2*U) * m^3) + (3 * ((1 + √3 * sobolevFactor Λ ^ 3) * (√2*b)) +
        sobolevFactor Λ ^ 2 * (K' * (F^2*U) * m^3)) ≤ _
    have h₅ : 3 * ((1 + √3 * sobolevFactor Λ ^ 3) * (√2*b)) = W * b := by ring
    rw [h₅]
    linarith

end Curvature.Optical.Lapse
