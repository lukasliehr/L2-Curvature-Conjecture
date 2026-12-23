import Curvature.Terminal.UnitSystem.Step

/-!
# All-order interior coordinate estimate

Theorem `st:terminal-all:bound`. The scale of the elliptic step is chosen
with `η R^{2m} = max (η, X(t))`. If the distance of the radii times `R²` is
large, the error is absorbed by the norm on the larger ball. Otherwise
it is a power of the inverse distance times `η`. The supremum of
`(2-s)^m W(s)` removes the remaining term. The constant depends on `m`
only.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open DivCurl (TimeOrientation MaximalVacuum)
local notation "I" => 𝓘(ℝ,X)
universe u₁ u₂ u₃ u₄

/-- The constant of the theorem in terms of the constant of the step. -/
def absorbed (m : ℕ) (B : ℝ) : ℝ := 2 ^ (m+1) * (2*B*(2 ^ (m+2) * B) ^ (2*m))

section Real

variable {m : ℕ} {B η H : ℝ} {W Y : ℝ → ℝ}

/-- One step with the error absorbed by the larger ball. -/
theorem absorb_step (hm : 1 ≤ m) (hB : 1 ≤ B) (hη : 0 < η) (hH : 0 ≤ H)
    (hY₀ : ∀ t ≤ 2, 0 ≤ Y t) (hYW : ∀ t ≤ 2, Y t ≤ W t)
    (h : ∀ s t R : ℝ, 1 ≤ s → s < t → t ≤ 2 → 1 ≤ R → Y t ≤ η * R ^ (2*m) →
      W s ≤ B * (H + η * (R ^ (2*m-1) + (t-s)⁻¹ * R ^ (2*m-2))))
    {s t : ℝ} (hs : 1 ≤ s) (hst : s < t) (ht : t ≤ 2) :
    W s ≤ 2*B*(2 ^ (m+2) * B) ^ (2*m) * (H + ((t-s)⁻¹) ^ m * η) + (2 ^ (m+1))⁻¹ * W t := by
  let L : ℝ := 2 ^ (m+2) * B
  have hB₀ : 0 < B := one_pos.trans_le hB
  have h2 : (1:ℝ) ≤ 2 ^ (m+2) := one_le_pow₀ one_le_two
  have hL : 1 < L := by
    have h3 : (2:ℝ) ≤ 2 ^ (m+2) := le_self_pow₀ one_le_two (by omega)
    change 1 < 2 ^ (m+2) * B
    nlinarith
  have hL₀ : 0 < L := one_pos.trans hL
  have hd : 0 < t-s := sub_pos.mpr hst
  have hd₁ : t-s ≤ 1 := by linarith
  have hdi : 0 < (t-s)⁻¹ := inv_pos.mpr hd
  obtain ⟨R,hR,he⟩ := Interpolation.scale m hη.le (le_max_left η (Y t))
    (fun hz => (hη.ne' hz).elim) (fun hz => by omega)
  have hR₀ : 0 < R := one_pos.trans_le hR
  have hw := h s t R hs hst ht hR ((le_max_right _ _).trans he.ge)
  have hW : 0 ≤ W t := (hY₀ t ht).trans (hYW t ht)
  have hC : B ≤ 2*B*L ^ (2*m) := by nlinarith [one_le_pow₀ (n := 2*m) hL.le]
  have hp₁ : η * R ^ (2*m) = η * R ^ (2*m-1) * R := by
    rw [mul_assoc,← pow_succ]
    congr 2
    omega
  have hp₂ : η * R ^ (2*m) = η * R ^ (2*m-2) * R ^ 2 := by
    rw [mul_assoc,← pow_add]
    congr 2
    omega
  by_cases hc : L ^ 2 ≤ (t-s) * R ^ 2
  · -- the scale is large, the error is absorbed
    have hRL : L ≤ R := by
      refine le_of_sq_le_sq (hc.trans ?_) hR₀.le
      exact mul_le_of_le_one_left (sq_nonneg _) hd₁
    have hR₁ : 1 < R ^ (2*m) := one_lt_pow₀ (hL.trans_le hRL) (by omega)
    have hY : η * R ^ (2*m) = Y t := by
      rw [he]
      refine max_eq_right (le_of_not_ge fun hle => ?_)
      rw [max_eq_left hle] at he
      nlinarith
    have h₁ : η * R ^ (2*m-1) ≤ Y t / L := by
      rw [le_div_iff₀ hL₀,← hY,hp₁]
      exact mul_le_mul_of_nonneg_left hRL (by positivity)
    have h₂ : η * ((t-s)⁻¹ * R ^ (2*m-2)) ≤ Y t / L := by
      rw [le_div_iff₀ hL₀,← hY,hp₂]
      have h₃ : (t-s)⁻¹ * L ≤ R ^ 2 := by
        rw [inv_mul_le_iff₀ hd]
        nlinarith
      calc
        _ = η * R ^ (2*m-2) * ((t-s)⁻¹ * L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
    have h₄ : B * (Y t / L) = (2 ^ (m+2))⁻¹ * Y t := by
      change B * (Y t / (2 ^ (m+2) * B)) = _
      field_simp
    have h₅ : (2:ℝ) * (2 ^ (m+2))⁻¹ = (2 ^ (m+1))⁻¹ := by
      rw [pow_succ 2 (m+1),mul_inv]
      ring
    have h₆ : B * (η * (R ^ (2*m-1) + (t-s)⁻¹ * R ^ (2*m-2))) ≤ (2 ^ (m+1))⁻¹ * W t := by
      calc
        _ ≤ B * (Y t / L + Y t / L) :=
          mul_le_mul_of_nonneg_left (by rw [mul_add]; exact add_le_add h₁ h₂) hB₀.le
        _ = (2 ^ (m+1))⁻¹ * Y t := by rw [mul_add,h₄,← h₅]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hYW t ht) (by positivity)
    have h₇ : B * H ≤ 2*B*L ^ (2*m) * (H + ((t-s)⁻¹) ^ m * η) :=
      mul_le_mul hC (le_add_of_nonneg_right (by positivity)) hH (by positivity)
    calc
      _ ≤ B * H + B * (η * (R ^ (2*m-1) + (t-s)⁻¹ * R ^ (2*m-2))) := hw.trans_eq (by ring)
      _ ≤ _ := add_le_add h₇ h₆
  · -- the scale is a power of the inverse distance
    have hR₂ : R ^ 2 ≤ L ^ 2 * (t-s)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ hd,mul_comm]
      exact (not_le.mp hc).le
    have h₁ : R ^ (2*m-1) ≤ L ^ (2*m) * ((t-s)⁻¹) ^ m := by
      calc
        _ ≤ R ^ (2*m) := pow_le_pow_right₀ hR (by omega)
        _ = (R ^ 2) ^ m := pow_mul _ _ _
        _ ≤ (L ^ 2 * (t-s)⁻¹) ^ m := pow_le_pow_left₀ (sq_nonneg _) hR₂ _
        _ = _ := by rw [mul_pow,← pow_mul]
    have h₂ : (t-s)⁻¹ * R ^ (2*m-2) ≤ L ^ (2*m) * ((t-s)⁻¹) ^ m := by
      calc
        _ = (t-s)⁻¹ * (R ^ 2) ^ (m-1) := by rw [← pow_mul]; congr 2; omega
        _ ≤ (t-s)⁻¹ * (L ^ 2 * (t-s)⁻¹) ^ (m-1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hR₂ _) hdi.le
        _ = L ^ (2*(m-1)) * ((t-s)⁻¹) ^ m := by
          rw [mul_pow,← pow_mul,mul_left_comm,← pow_succ']
          congr 2
          omega
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL.le (by omega)) (by positivity)
    have h₃ : 0 ≤ (2 ^ (m+1))⁻¹ * W t := by positivity
    have h₄ : B * (η * (R ^ (2*m-1) + (t-s)⁻¹ * R ^ (2*m-2))) ≤
        2*B*L ^ (2*m) * (((t-s)⁻¹) ^ m * η) := by
      calc
        _ ≤ B * (η * (L ^ (2*m) * ((t-s)⁻¹) ^ m + L ^ (2*m) * ((t-s)⁻¹) ^ m)) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ B * H + B * (η * (R ^ (2*m-1) + (t-s)⁻¹ * R ^ (2*m-2))) := hw.trans_eq (by ring)
      _ ≤ 2*B*L ^ (2*m) * H + 2*B*L ^ (2*m) * (((t-s)⁻¹) ^ m * η) :=
        add_le_add (mul_le_mul_of_nonneg_right hC hH) h₄
      _ ≤ _ := by rw [← mul_add]; exact le_add_of_nonneg_right h₃

/-- The supremum of `(2-s)^m W(s)`. -/
theorem absorb (hm : 1 ≤ m) (hB : 1 ≤ B) (hη : 0 < η) (hH : 0 ≤ H)
    (hY₀ : ∀ t ≤ 2, 0 ≤ Y t) (hYW : ∀ t ≤ 2, Y t ≤ W t)
    (hmono : ∀ s t, s ≤ t → t ≤ 2 → W s ≤ W t)
    (h : ∀ s t R : ℝ, 1 ≤ s → s < t → t ≤ 2 → 1 ≤ R → Y t ≤ η * R ^ (2*m) →
      W s ≤ B * (H + η * (R ^ (2*m-1) + (t-s)⁻¹ * R ^ (2*m-2)))) :
    W 1 ≤ absorbed m B * (H + η) := by
  let C : ℝ := 2*B*(2 ^ (m+2) * B) ^ (2*m)
  have hB₀ : 0 < B := one_pos.trans_le hB
  have hC : 0 ≤ C := by positivity
  have hW (t : ℝ) (ht : t ≤ 2) : 0 ≤ W t := (hY₀ t ht).trans (hYW t ht)
  let V : Set ℝ := (fun s => (2-s) ^ m * W s) '' Ico 1 2
  have hne : V.Nonempty := ⟨_,1,by norm_num,rfl⟩
  have hbd : BddAbove V := by
    refine ⟨W 2,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    have h₁ : (2-s) ^ m ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
    exact (mul_le_mul h₁ (hmono s 2 hs.2.le le_rfl) (hW s hs.2.le) zero_le_one).trans_eq
      (one_mul _)
  have hstep : sSup V ≤ C * (H + 2 ^ m * η) + 1/2 * sSup V := by
    refine csSup_le hne ?_
    rintro _ ⟨s,hs,rfl⟩
    have h2s : 0 < 2-s := by linarith [hs.2]
    let t := (s+2)/2
    have ht : t ∈ Ico (1:ℝ) 2 := ⟨by change 1 ≤ (s+2)/2; linarith [hs.1],
      by change (s+2)/2 < 2; linarith [hs.2]⟩
    have hts : t-s = (2-s)/2 := by change (s+2)/2-s = _; ring
    have h2t : 2-t = (2-s)/2 := by change 2-(s+2)/2 = _; ring
    have hst : s < t := by linarith [half_pos h2s]
    have hw := absorb_step hm hB hη hH hY₀ hYW h hs.1 hst ht.2.le
    have hV : (2-t) ^ m * W t ≤ sSup V := le_csSup hbd ⟨t,ht,rfl⟩
    have hp : (2-s) ^ m * ((t-s)⁻¹) ^ m = 2 ^ m := by
      rw [← mul_pow,hts]
      congr 1
      field_simp
    have hq : (2-s) ^ m * (2 ^ (m+1))⁻¹ = 1/2 * (2-t) ^ m := by
      rw [h2t,div_pow,pow_succ,mul_inv]
      ring
    have h₁ : (2-s) ^ m ≤ 1 := pow_le_one₀ h2s.le (by linarith [hs.1])
    calc
      (2-s) ^ m * W s ≤ (2-s) ^ m * (C * (H + ((t-s)⁻¹) ^ m * η) + (2 ^ (m+1))⁻¹ * W t) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = C * ((2-s) ^ m * H + ((2-s) ^ m * ((t-s)⁻¹) ^ m) * η) +
          ((2-s) ^ m * (2 ^ (m+1))⁻¹) * W t := by ring
      _ = C * ((2-s) ^ m * H + 2 ^ m * η) + 1/2 * ((2-t) ^ m * W t) := by rw [hp,hq]; ring
      _ ≤ C * (H + 2 ^ m * η) + 1/2 * sSup V := by
        refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hC)
          (mul_le_mul_of_nonneg_left hV (by norm_num))
        exact mul_le_of_le_one_left hH h₁
  have h₁ : W 1 ≤ sSup V := by
    refine le_csSup hbd ⟨1,by norm_num,?_⟩
    norm_num
  have h2m : (1:ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  calc
    W 1 ≤ 2 * (C * (H + 2 ^ m * η)) := by linarith
    _ ≤ 2 * (C * (2 ^ m * H + 2 ^ m * η)) := by gcongr; exact le_mul_of_one_le_left hH h2m
    _ = _ := by
      change _ = 2 ^ (m+1) * C * (H + η)
      rw [pow_succ]
      ring

end Real

/-- **Theorem** `st:terminal-all:bound`, equation
`repair:terminal-all:bound`. -/
theorem interior_bound (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type u₁} {K : Type u₂} {M : Type u₃} {N : Type u₄}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
      [IsManifold I ∞ M] [IsManifold J ∞ N]
      {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
      {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
      {χ : OpenPartialHomeomorph M X}
      [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {η : ℝ},
      Setting h χ m η → η ≤ ellipticThreshold →
        Terminal.H (m+2) 1 (difference (metric (g := g) (j := j) χ)) +
            Terminal.H (m+1) 1 (matrix (second h χ)) + Terminal.H m 1 (curvature h χ) ≤
          ENNReal.ofReal C * (jetSize h χ m + ENNReal.ofReal η) := by
  obtain ⟨B,hB,hb⟩ := elliptic_step.{u₁,u₂,u₃,u₄} m hm
  have hC : 0 < absorbed m B := by unfold absorbed; positivity
  refine ⟨absorbed m B,hC,?_⟩
  intro F K M N _ _ _ _ _ _ _ _ J _ _ g j T o h χ _ _ _ η S hη
  have hη₀ := S.positive
  by_cases hj : jetSize h χ m = ⊤
  · rw [hj,top_add,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  have hu : closedBall (0:X) 2 ⊆ χ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans S.target
  have hX {t : ℝ} (ht : t ≤ 2) : Xsize h χ m t < ⊤ :=
    ENNReal.add_lt_top.mpr
      ⟨finite_H χ.open_target ((closedBall_subset_closedBall ht).trans hu)
        (metric_smooth h χ S.chart) _,
      finite_H χ.open_target ((closedBall_subset_closedBall ht).trans hu)
        (second_smooth h χ S.chart) _⟩
  have hW {t : ℝ} (ht : t ≤ 2) : Wsize h χ m t ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨hX ht,finite_H χ.open_target
      ((closedBall_subset_closedBall ht).trans hu) (curvature_smooth h χ S.chart) _⟩).ne
  have hreal := absorb (W := fun t => (Wsize h χ m t).toReal) (Y := fun t => (Xsize h χ m t).toReal)
    (H := (jetSize h χ m).toReal) hm hB hη₀ ENNReal.toReal_nonneg
    (fun t _ => ENNReal.toReal_nonneg)
    (fun t ht => ENNReal.toReal_mono (hW ht) (self_le_add_right _ _))
    (fun s t hst ht => ENNReal.toReal_mono (hW ht) ?_)
    (fun s t R hs hst ht hR hx => ?_)
  · have hle : Wsize h χ m 1 ≤ ENNReal.ofReal (absorbed m B * ((jetSize h χ m).toReal + η)) :=
      (ENNReal.le_ofReal_iff_toReal_le (hW one_le_two) (by positivity)).mpr hreal
    refine hle.trans_eq ?_
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_add ENNReal.toReal_nonneg hη₀.le,
      ENNReal.ofReal_toReal hj]
  · have ht' := (closedBall_subset_closedBall ht).trans hu
    exact add_le_add (add_le_add (H_mono hst χ.open_target ht' (metric_smooth h χ S.chart) _)
      (H_mono hst χ.open_target ht' (second_smooth h χ S.chart) _))
      (H_mono hst χ.open_target ht' (curvature_smooth h χ S.chart) _)
  · have hR₀ : 0 ≤ R := zero_le_one.trans hR
    have hd : 0 ≤ (t-s)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hst.le)
    have hw := hb S hη hs hst ht hR
      ((ENNReal.le_ofReal_iff_toReal_le (hX ht).ne (by positivity)).mpr hx)
    have hr := ENNReal.toReal_mono (by finiteness) hw
    rwa [ENNReal.toReal_mul,ENNReal.toReal_add hj ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (zero_le_one.trans hB),ENNReal.toReal_ofReal (by positivity)] at hr

end Curvature.Terminal.UnitSystem
