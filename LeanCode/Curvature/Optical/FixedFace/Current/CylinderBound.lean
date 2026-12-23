import Curvature.Optical.Cylinder.Twisted
import Curvature.Optical.FixedFace.Current.CylinderSources

/-!
# The pointwise current inequality on the cylinder

For `st:fd109-1:cylinder-energy`. With a cut-off multiplier m the divergence of the current bounds
half the square of the derivative array of `m k`, up to the squares of the curvature size, of the
Hessian of the lapse and of the squares of k and a. The comparison map `𝒦` and its derivative are
bounded by k and its derivative.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace

section Arrays

variable {E : Type*} {P Q T : Fin 3 → Fin 3 → Fin 3 → E → ℝ} {m : ℝ} {z : E}

private theorem split_sq {m p t : ℝ} (hm : m ^ 2 ≤ 1) :
    (m * p + t) ^ 2 ≤ 2 * p ^ 2 + 2 * t ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hm (sq_nonneg p)
  linarith only [h,sq_nonneg (m * p - t)]

/-- The alternating part after a multiplier of size at most one. -/
theorem curlSq_split (hm : m ^ 2 ≤ 1) (H : ∀ i j a, Q i j a z = m * P i j a z + T i j a z) :
    curlSq Q z ≤ 2 * curlSq P z + 8 * tripleSq T z := by
  have h : curlSq Q z ≤ 2 * curlSq P z + 2 * curlSq T z := by
    simp only [curlSq,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
    refine le_trans (le_of_eq ?_) (split_sq (p := P i j a z - P j i a z)
      (t := T i j a z - T j i a z) hm)
    rw [H,H]
    ring
  linarith only [h,curlSq_le T z]

/-- The trace after a multiplier of size at most one. -/
theorem traceSq_split (hm : m ^ 2 ≤ 1) (H : ∀ i j a, Q i j a z = m * P i j a z + T i j a z) :
    traceSq Q z ≤ 2 * traceSq P z + 6 * tripleSq T z := by
  have h : traceSq Q z ≤ 2 * traceSq P z + 2 * traceSq T z := by
    simp only [traceSq,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    refine le_trans (le_of_eq ?_) (split_sq (p := ∑ i, P i i a z) (t := ∑ i, T i i a z) hm)
    simp only [H,Finset.sum_add_distrib,Finset.mul_sum]
  linarith only [h,traceSq_le T z]

theorem tripleSq_outer (d : Fin 3 → ℝ) (f : Fin 3 → Fin 3 → E → ℝ) (z : E) :
    tripleSq (fun i j a z => d i * f j a z) z = (∑ i, d i ^ 2) * arraySq f z := by
  simp only [tripleSq,arraySq,mul_pow,← Finset.mul_sum,← Finset.sum_mul]

end Arrays

end Curvature.Optical.FixedFace

namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open FixedFace
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

/-- The entries of `m k` in the adapted frame. -/
def cutEntry (m : Base → ℝ) (j a : Fin 3) (y : Base) : ℝ := m y * A.formEntry A.kForm j a y

/-- The derivative array of k in the frame `(L,e₁,e₂)`. -/
abbrev firstK : Fin 3 → Fin 3 → Fin 3 → Base → ℝ :=
  firstArray D A.field A.coefficient (A.formEntry A.kForm)

/-- The derivative array of `m k`. -/
abbrev firstCut (m : Base → ℝ) : Fin 3 → Fin 3 → Fin 3 → Base → ℝ :=
  firstArray D A.field A.coefficient (A.cutEntry m)

/-- The current field of `m k`. -/
def cutCurrent (m : Base → ℝ) (y : Base) : Base :=
  ∑ i, currentArray D A.field A.coefficient (A.cutEntry m) i y • A.field i y

/-- The square length of k does not depend on the frame of the slice. -/
theorem entries_size (C : Connection.Setting I g t) (hz : z ∈ D) :
    ‖A.kEntries z‖ ^ 2 = C.normSqK (A.Φ z) := by
  let L (F G : TangentSpace I (A.Φ z) →ₗ[ℝ] ℝ) :
      TangentSpace I (A.Φ z) →ₗ[ℝ] TangentSpace I (A.Φ z) →ₗ[ℝ] ℝ := F.smulRight G
  have h₁ (i : Fin 3) := frame_trace C hz (L (A.kForm z (A.spatialFrame i z)).toLinearMap
    (A.kForm z (A.spatialFrame i z)).toLinearMap)
  let F (j : Fin 3) : TangentSpace I (A.Φ z) →ₗ[ℝ] ℝ :=
    { toFun := fun Y => A.kForm z Y (C.e j.succ (A.Φ z))
      map_add' := fun Y Y' => by rw [map_add,add_apply]
      map_smul' := fun c Y => by rw [map_smul,smul_apply]; rfl }
  have h₂ (j : Fin 3) := frame_trace C hz (L (F j) (F j))
  rw [← A.array_size,arraySq,Connection.Setting.normSqK]
  have e₁ (i : Fin 3) : ∑ a, A.formEntry A.kForm i a z ^ 2 =
      ∑ j : Fin 3, A.kForm z (A.spatialFrame i z) (C.e j.succ (A.Φ z)) ^ 2 :=
    (Finset.sum_congr rfl fun j _ => sq _).trans ((h₁ i).trans
      (Finset.sum_congr rfl fun j _ => (sq _).symm))
  have e₂ (j : Fin 3) : ∑ i, A.kForm z (A.spatialFrame i z) (C.e j.succ (A.Φ z)) ^ 2 =
      ∑ i : Fin 3, C.k i j (A.Φ z) ^ 2 :=
    (Finset.sum_congr rfl fun i _ => sq _).trans ((h₂ j).trans
      (Finset.sum_congr rfl fun i _ => (sq _).symm))
  simp only [e₁]
  rw [Finset.sum_comm]
  simp only [e₂]
  exact Finset.sum_comm

theorem cut_smooth (C : Connection.Setting I g t) {m : Base → ℝ} (hm : ContDiffOn ℝ ∞ m D)
    (j a : Fin 3) : ContDiffOn ℝ ∞ (A.cutEntry m j a) D := hm.mul (A.kForm_smooth C j a)

theorem cutCurrent_smooth (C : Connection.Setting I g t) {m : Base → ℝ}
    (hm : ContDiffOn ℝ ∞ m D) : ContDiffOn ℝ ∞ (A.cutCurrent m) D :=
  ContDiffOn.sum fun i _ => (A.faceFrame.currentArray_smooth A.coefficient_smooth
    (A.cut_smooth C hm) i).smul (A.frame_smooth i)

/-- The elementary part of the current inequality. -/
private theorem absorb {p k V c r q G N α d J : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h₁ : c + r ≤ 64 * (G + N + k ^ 2)) (h₂ : q ≤ 72 * (G + k ^ 2 + α))
    (H : p ^ 2 ≤ V + (c ^ 2 + 2 * r ^ 2 + 10 * (d * k ^ 2)) +
      36 * (2 * q * k ^ 2 + √2 * k * k * p)) (hJ : V = J) :
    1/2 * p ^ 2 ≤ J + (40000 * (G ^ 2 + N ^ 2 + (k ^ 2) ^ 2 + α ^ 2) + 10 * d * k ^ 2) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hκ := sq_nonneg k
  have e₁ : 36 * (√2 * k * k * p) ≤ 1/2 * p ^ 2 + 1296 * (k ^ 2) ^ 2 := by
    have h := sq_nonneg (p - 36 * √2 * k ^ 2)
    have he : (p - 36 * √2 * k ^ 2) ^ 2 =
        p ^ 2 - 72 * (√2 * k * k * p) + 1296 * √2 ^ 2 * (k ^ 2) ^ 2 := by ring
    rw [he,hs] at h
    linarith only [h]
  have e₂ : c ^ 2 + 2 * r ^ 2 ≤ 24576 * (G ^ 2 + N ^ 2 + (k ^ 2) ^ 2) := by
    have h := pow_le_pow_left₀ (add_nonneg hc hr) h₁ 2
    have h₃ : (G + N + k ^ 2) ^ 2 ≤ 3 * (G ^ 2 + N ^ 2 + (k ^ 2) ^ 2) := by
      linarith only [sq_nonneg (G - N),sq_nonneg (G - k ^ 2),sq_nonneg (N - k ^ 2)]
    rw [mul_pow] at h
    linarith only [h,h₃,mul_nonneg hc hr,sq_nonneg c]
  have e₃ : 72 * (q * k ^ 2) ≤ 5184 * (1/2 * G ^ 2 + 2 * (k ^ 2) ^ 2 + 1/2 * α ^ 2) := by
    have h := mul_le_mul_of_nonneg_right h₂ hκ
    linarith only [h,sq_nonneg (G - k ^ 2),sq_nonneg (α - k ^ 2)]
  rw [← hJ]
  linarith only [H,e₁,e₂,e₃,sq_nonneg G,sq_nonneg N,sq_nonneg (k ^ 2),sq_nonneg α]

/-- **The current inequality.** The multiplier has size at most one and slope at most `√d`. -/
theorem current_bound (C : Connection.Setting I g t) (hn : ∀ p, 1/2 ≤ lapse I g t p)
    (hv : C.metric.Vacuum) {m : Base → ℝ} (hm : ContDiffOn ℝ ∞ m D) (h₁ : ∀ z, m z ^ 2 ≤ 1)
    {d : ℝ} (hz : z ∈ D) (hd : ∑ i, FixedFace.along D A.field m i z ^ 2 ≤ d) :
    1/2 * tripleSq (A.firstCut m) z ≤ Chart.divergenceWithin A.h D (A.cutCurrent m) z +
      (40000 * (A.goodRows z ^ 2 + C.hessianSize (A.Φ z) ^ 2 + (‖A.kEntries z‖ ^ 2) ^ 2 +
        C.normSqA (A.Φ z) ^ 2) + 10 * d * ‖A.kEntries z‖ ^ 2) := by
  have F := A.faceFrame
  have hf (j a) := A.cut_smooth C hm j a
  have hP (i j a : Fin 3) : A.firstCut m i j a z = m z * A.firstK i j a z +
      FixedFace.along D A.field m i z * A.formEntry A.kForm j a z :=
    F.first_mul hm (A.kForm_smooth C) hz i j a
  have H := F.divergence_current A.coefficient_smooth (fun z hz => A.coefficient_skew hz) hf hz
  obtain ⟨ht,hR⟩ := A.twisted C hn hv z hz
  rw [← A.entries_size C hz] at ht hR
  have hk := norm_nonneg (A.kEntries z)
  have ha : arraySq (A.cutEntry m) z ≤ ‖A.kEntries z‖ ^ 2 := by
    rw [← A.array_size]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
    rw [cutEntry,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (h₁ z)
  have hT : tripleSq (fun i j a z => FixedFace.along D A.field m i z *
      A.formEntry A.kForm j a z) z ≤ d * ‖A.kEntries z‖ ^ 2 := by
    have h := tripleSq_outer (fun i => FixedFace.along D A.field m i z) (A.formEntry A.kForm) z
    have he : tripleSq (fun i j a z => FixedFace.along D A.field m i z *
        A.formEntry A.kForm j a z) z = (∑ i, FixedFace.along D A.field m i z ^ 2) *
          arraySq (A.formEntry A.kForm) z := h
    rw [he,A.array_size]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have hc := curlSq_split (T := fun i j a z => FixedFace.along D A.field m i z *
    A.formEntry A.kForm j a z) (h₁ z) hP
  have hr := traceSq_split (T := fun i j a z => FixedFace.along D A.field m i z *
    A.formEntry A.kForm j a z) (h₁ z) hP
  rw [A.curl_array C hz] at hc
  rw [A.trace_array C hz] at hr
  rw [A.curvature_size hz,Real.sqrt_sq (show 0 ≤ A.curvatureSize z from Real.sqrt_nonneg _)] at H
  have hs : √(tripleSq (A.firstCut m) z) ^ 2 = tripleSq (A.firstCut m) z :=
    Real.sq_sqrt (tripleSq_nonneg _ _)
  have hq : √(arraySq (A.cutEntry m) z) ≤ ‖A.kEntries z‖ :=
    (Real.sqrt_le_sqrt ha).trans_eq (Real.sqrt_sq hk)
  have hq₀ : 0 ≤ A.curvatureSize z := Real.sqrt_nonneg _
  have hB := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ha (mul_nonneg zero_le_two hq₀))
    (mul_le_mul_of_nonneg_right (mul_le_mul (A.difference_size hz) hq (Real.sqrt_nonneg _)
      (by positivity)) (Real.sqrt_nonneg (tripleSq (A.firstCut m) z))))
        (show (0:ℝ) ≤ 36 by norm_num)
  have h₀ := (abs_le.mp (H.trans hB)).1
  rw [← hs]
  refine absorb (c := A.curlSize z) (r := A.traceSize z) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) ht hR ?_ rfl
  rw [hs]
  change -_ ≤ Chart.divergenceWithin A.h D (A.cutCurrent m) z - (tripleSq (A.firstCut m) z -
    1/2 * curlSq (A.firstCut m) z - traceSq (A.firstCut m) z) at h₀
  linarith only [h₀,hc,hr,hT]

/-! ## The map `𝒦` -/

theorem K_transfer (hz : z ∈ D) (Y : Base) :
    A.K z Y = A.transfer A.kForm z Y := by
  have hT : g (A.Φ z) (A.T (A.Φ z)) (A.K z Y) = 0 := A.K_spatial Y z hz
  refine (A.spatial_sum hz hT).trans ((Finset.sum_congr rfl fun a _ => ?_).trans
    (A.transfer_apply _ _ _).symm)
  exact congrArg (· • A.spatialFrame a z) (A.K_pair z Y _ (A.spatialFrame_spatial a z hz))

theorem K_size (hz : z ∈ D) :
    ∑ i, A.lengthSq z (A.K z (A.frame z i)) = ‖A.kEntries z‖ ^ 2 := by
  simp only [A.K_transfer hz]
  exact (A.transfer_norm _ hz).trans (A.array_size z)

theorem D_transfer (hz : z ∈ D) (V Y : Base) :
    A.D A.K z V Y = A.D (A.transfer A.kForm) z V Y := by
  have h : ∀ᶠ y in 𝓝[D] z, A.K y Y = A.transfer A.kForm y Y :=
    eventually_nhdsWithin_of_forall fun y hy => A.K_transfer hy Y
  have hn : A.nablaE (fun y => A.K y Y) z V = A.nablaE (fun y => A.transfer A.kForm y Y) z V := by
    rw [A.nablaE_full hz,A.nablaE_full hz,A.full_congr hz h]
  rw [Data.D,Data.D,hn,A.K_transfer hz]

/-- The derivative of `𝒦` is bounded by the derivative of k and the square of k. -/
theorem D_size (C : Connection.Setting I g t) (hz : z ∈ D) :
    √(A.square (A.D A.K) z) ≤ √2 * √(tripleSq A.firstK z) + 2 * ‖A.kEntries z‖ ^ 2 := by
  have hk := A.kForm_smooth C
  have hs (i j : Fin 3) : g (A.Φ z) (A.T (A.Φ z)) (A.D A.K z (A.frame z i) (A.frame z j)) = 0 := by
    rw [Data.D,map_sub,A.nablaE_spatial,A.K_spatial _ z hz,sub_zero]
  have hq (i j : Fin 3) : g (A.Φ z) (A.T (A.Φ z)) (A.Q z (A.frame z i) (A.frame z j)) = 0 := by
    rw [Q,map_sub,A.nablaE_spatial,A.identify_spatial hz,sub_zero]
  have he (i j a : Fin 3) : g (A.Φ z) (A.D A.K z (A.frame z i) (A.frame z j))
      (A.spatialFrame a z) = A.firstK i j a z +
        A.kForm z (A.Q z (A.frame z i) (A.frame z j)) (A.spatialFrame a z) := by
    rw [A.D_transfer hz,hk.transfer_deriv hz _ _ (A.spatialFrame_spatial a z hz),
      firstK,hk.first_array hz]
    rfl
  have hb (i j : Fin 3) : ∑ a, A.kForm z (A.Q z (A.frame z i) (A.frame z j))
      (A.spatialFrame a z) ^ 2 ≤
        A.lengthSq z (A.Q z (A.frame z i) (A.frame z j)) * ‖A.kEntries z‖ ^ 2 := by
    have h (a : Fin 3) : A.kForm z (A.Q z (A.frame z i) (A.frame z j)) (A.spatialFrame a z) ^ 2 ≤
        A.lengthSq z (A.Q z (A.frame z i) (A.frame z j)) *
          ∑ b, A.formEntry A.kForm b a z ^ 2 := by
      rw [A.square_sum hz (hq i j)]
      conv_lhs => rw [A.spatial_sum hz (hq i j)]
      simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
    rw [← Finset.mul_sum,Finset.sum_comm,← A.array_size]
    rfl
  have hQ : A.square A.Q z ≤ 2 * ‖A.kEntries z‖ ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (A.Q_bound hz) 2
    rwa [Real.sq_sqrt (by rw [A.Q_square hz]; positivity),mul_pow,
      Real.sq_sqrt zero_le_two] at h
  have hsum : A.square (A.D A.K) z ≤ 2 * tripleSq A.firstK z +
      2 * (2 * ‖A.kEntries z‖ ^ 2 * ‖A.kEntries z‖ ^ 2) := by
    have h₁ : A.square (A.D A.K) z = ∑ i, ∑ j, ∑ a, (A.firstK i j a z +
        A.kForm z (A.Q z (A.frame z i) (A.frame z j)) (A.spatialFrame a z)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine (A.square_sum hz (hs i j)).trans (Finset.sum_congr rfl fun a _ => ?_)
      rw [he]
    have h₂ : ∑ i, ∑ j, ∑ a, A.kForm z (A.Q z (A.frame z i) (A.frame z j))
        (A.spatialFrame a z) ^ 2 ≤ A.square A.Q z * ‖A.kEntries z‖ ^ 2 := by
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j).trans_eq ?_
      simp only [← Finset.sum_mul]
      rfl
    rw [h₁]
    calc
      _ ≤ ∑ i, ∑ j, ∑ a, (2 * A.firstK i j a z ^ 2 + 2 * A.kForm z
          (A.Q z (A.frame z i) (A.frame z j)) (A.spatialFrame a z) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
          add_sq_le.trans_eq (by ring)
      _ = 2 * tripleSq A.firstK z + 2 * ∑ i, ∑ j, ∑ a, A.kForm z
          (A.Q z (A.frame z i) (A.frame z j)) (A.spatialFrame a z) ^ 2 := by
        simp only [tripleSq,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := by
        have h₃ := h₂.trans (mul_le_mul_of_nonneg_right hQ (sq_nonneg ‖A.kEntries z‖))
        linarith only [h₃]
  have hp := Real.sq_sqrt (tripleSq_nonneg A.firstK z)
  have h₂ : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine Real.sqrt_le_iff.mpr ⟨by positivity,hsum.trans ?_⟩
  have h₀ : 0 ≤ √2 * √(tripleSq A.firstK z) * ‖A.kEntries z‖ ^ 2 := by positivity
  have h₅ : (√2 * √(tripleSq A.firstK z) + 2 * ‖A.kEntries z‖ ^ 2) ^ 2 =
      √2 ^ 2 * √(tripleSq A.firstK z) ^ 2 + 4 * (√2 * √(tripleSq A.firstK z) *
        ‖A.kEntries z‖ ^ 2) + 4 * (‖A.kEntries z‖ ^ 2 * ‖A.kEntries z‖ ^ 2) := by ring
  rw [h₅,h₂,hp]
  linarith only [h₀]

end Curvature.Optical.Cylinder.Data
