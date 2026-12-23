import Curvature.Aggregation.PrefixHeat.RayNorms

/-!
# The compact scalar on a face

For Lemma `st:fd147-3:cut-heat`, step 3. Let `f_r = χ₀τ(b-1)^r` and `e_r = ηκ^r` on a signed prefix
with face data and `|τ| ≤ K₀η`. Then `|f_r| ≤ K₀e_r` at every point of the closed slab. The product
rule gives `|d_Pf_r| ≤ Cκ^r(|χ|+|d_Pb|+|Lb|+|Bb|+|d_Pτ|)`. The norm `𝖲` of the sum on the right is
at most `K_fη`. This bounds `𝖲(d_Pf_r)`, and `|τ| ≤ 2|χ|` with the ray bound for `χ` bounds
`f_r(t)` in `L²(P_t)` at every time of the closed interval. The constants do not depend on `r`.
-/

open Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PrefixHeat

open Angular (Space Sphere)
open AngularCutoff (Weights.lapse Weights.powers)
open FIO.Face
open Optical Optical.AngularGeometry
open Optical.Buffer (BufferSlab ordinaryLength ordinaryLength_nonneg)

/-! ### The screen differential of a density -/

section Density
variable {S K : ℝ} {B : BufferSlab S K} {θ : Sphere} {χ₀ : Space → ℝ} {q : ℝ × Space}
    {A W : ℝ[X]} {m k a : ℝ}

/-- `|d_P(χ₀τA(b))| ≤ am(1+k)(|χ|+|d_Pb|+|Lb|+|Bb|+|d_Pτ|)`. -/
theorem density_slope (hχ : ContDiff ℝ ∞ χ₀) (h : PointBounds B θ χ₀ q A W m k a) :
    B.phase.size q θ (one (B.phase.gradP θ (cutTau B θ χ₀ A) q)) ≤
      a * m * (1 + k) * (ordinaryLength B.phase θ .chi q + raySum B θ q) := by
  obtain ⟨hm,hk,ha⟩ := h.nonneg
  obtain ⟨a₀,a₁,-,-⟩ := h.cuts
  have hq := h.slab
  have ht : |PhaseSlab.tau B.phase q θ| ≤ 2 * ordinaryLength B.phase θ .chi q :=
    Buffer.tau_le B.phase θ hq
  have h₁ := screen_split hq B.phase θ (cutTau_smooth hχ A) (expansion_smooth (B := B) (θ := θ))
    (cutTau_gradient hχ hq A)
  have h₂ := PhaseSlab.length_add_le (D := B.slab) hq
    ((PhaseSlab.tau B.phase q θ * A.eval (B.phase.b q θ)) • B.slab.grad q (cutoff₀ χ₀))
      ((cutoff₀ χ₀ q * PhaseSlab.tau B.phase q θ * (derivative A).eval (B.phase.b q θ)) •
        B.slab.grad q fun q => B.phase.b q θ)
  rw [PhaseSlab.length_smul,PhaseSlab.length_smul,abs_mul,abs_mul,abs_mul] at h₂
  rw [abs_mul (cutoff₀ χ₀ q)] at h₁
  have hx₀ : 0 ≤ ordinaryLength B.phase θ .chi q := ordinaryLength_nonneg B.phase θ .chi q
  have hw₀ : 0 ≤ raySum B θ q := raySum_nonneg B θ q
  have ht₀ : 0 ≤ |PhaseSlab.tau B.phase q θ| := abs_nonneg _
  have hl (V : Space) : 0 ≤ B.slab.length q V := Real.sqrt_nonneg _
  have b₁ : |PhaseSlab.tau B.phase q θ| * |A.eval (B.phase.b q θ)| *
      B.slab.length q (B.slab.grad q (cutoff₀ χ₀)) ≤ |PhaseSlab.tau B.phase q θ| * m * a :=
    mul_le_mul (mul_le_mul_of_nonneg_left h.value ht₀) a₁ (hl _) (mul_nonneg ht₀ hm)
  have b₂ : |cutoff₀ χ₀ q| * |PhaseSlab.tau B.phase q θ| * |(derivative A).eval (B.phase.b q θ)| *
      B.slab.length q (B.slab.grad q fun q => B.phase.b q θ) ≤
        a * |PhaseSlab.tau B.phase q θ| * m * raySum B θ q :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right a₀ ht₀) h.slope (abs_nonneg _)
      (mul_nonneg ha ht₀)) (gradb_le hq) (hl _) (mul_nonneg (mul_nonneg ha ht₀) hm)
  have b₃ : |cutoff₀ χ₀ q| * |A.eval (B.phase.b q θ)| *
      B.phase.size q θ (one (B.phase.gradP θ (fun q => PhaseSlab.tau B.phase q θ) q)) ≤
        a * m * raySum B θ q :=
    mul_le_mul (mul_le_mul a₀ h.value (abs_nonneg _) ha) (dPtau_le (B := B) (θ := θ) q)
      (B.phase.size_nonneg _) (mul_nonneg ha hm)
  set x := ordinaryLength B.phase θ .chi q
  set w := raySum B θ q
  set t := |PhaseSlab.tau B.phase q θ|
  have b₄ : t + t * w + w ≤ (1 + k) * (x + w) := by
    have e₁ : t * w ≤ k * w := mul_le_mul_of_nonneg_right h.trace hw₀
    have e₂ : 1 * x ≤ k * x := mul_le_mul_of_nonneg_right h.one_le hx₀
    nlinarith
  calc _ ≤ t * m * a + a * t * m * w + a * m * w :=
        h₁.trans (add_le_add (h₂.trans (add_le_add b₁ b₂)) b₃)
    _ = a * m * (t + t * w + w) := by ring
    _ ≤ a * m * ((1 + k) * (x + w)) := mul_le_mul_of_nonneg_left b₄ (mul_nonneg ha hm)
    _ = _ := by ring

end Density

/-! ### Signed prefixes -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- The constants of the cutoff coefficients and of the powers of `b - 1` are fixed by `K_f`. -/
theorem exists_sourceConstants {Kf : ℝ} (hK : 1 ≤ Kf) : ∃ c₀ Cw : ℝ, 0 < c₀ ∧ 0 < Cw ∧
    ∀ {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η} {Raff : ℝ}
      (h : X.FaceInput Kf Raff), SourceConstants h c₀ Cw := by
  obtain ⟨c₀,hc₀,hcut⟩ := prefix_cutoff (p := p) hK
  obtain ⟨Cw,hCw,hw⟩ := Weights.powers
  exact ⟨c₀,Cw,hc₀,hCw,fun {C} _ _ _ _ h =>
    ⟨hc₀,hCw,fun θ q hq => hcut C h θ q hq,hw⟩⟩

variable {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η} {Kf Raff K₀ : ℝ}

/-- `|f_r| ≤ |τ|κ^r ≤ K₀e_r` at every point of the closed slab, also for `r = 0`. -/
theorem symbol_value (r : ℕ) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    |X.f r q θ| ≤ |X.tau q θ| * (1/64) ^ r ∧
      (|X.tau q θ| ≤ K₀ * η → |X.f r q θ| ≤ K₀ * X.e r) := by
  have h₁ : |X.f r q θ| ≤ |X.tau q θ| * (1/64) ^ r := by
    obtain ⟨g₀,g₁⟩ := C.range q.2
    have g₂ : |X.b q θ - 1| ^ r ≤ (1/64) ^ r :=
      pow_le_pow_left₀ (abs_nonneg _) ((X.near q hq θ).trans (by norm_num)) r
    rw [SignedPrefix.f,abs_mul,abs_mul,abs_pow,abs_of_nonneg g₀]
    refine mul_le_mul ?_ g₂ (by positivity) (abs_nonneg _)
    exact mul_le_of_le_one_left (abs_nonneg _) g₁
  refine ⟨h₁,fun ht => h₁.trans ?_⟩
  rw [SignedPrefix.e,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

variable (h : X.FaceInput Kf Raff) (r : ℕ) (v : ℝ) (θ : Sphere)
include h

/-- The symbol is continuous on the closed slab. -/
theorem symbol_continuous : ContinuousOn (fun q => X.f r q θ) (Icc 0 S ×ˢ univ) := by
  rw [prefix_symbol h r θ]
  exact (Buffer.function_contDiff (cutTau_smooth C.smooth (Weights.lapse r))).continuousOn

/-- `𝖲(f_r) ≤ 2K_fe_r`. -/
theorem symbol_ray : (X.charts.chart θ).faceR v (fun q => X.f r q θ) ≤
    ENNReal.ofReal (2 * Kf * X.e r) := by
  have hχ := at_angle (continuous_chiLength (prefixSlab h)) θ
  have h₁ := h.ray_dom (f := fun q => X.f r q θ) hχ (a := 2 * (1/64) ^ r) (by positivity)
    (fun q hq => ?_) v θ
  · have h₂ : (X.charts.chart θ).faceR v (ordinaryLength X.phase θ .chi) ≤
        ENNReal.ofReal (Kf * η) := by
      refine le_trans ?_ (h.rays v θ)
      exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
        le_self_add)))
    refine (h₁.trans (mul_le_mul_right h₂ _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),SignedPrefix.e]
    exact congrArg ENNReal.ofReal (by ring)
  · have h₃ : |X.tau q θ| ≤ 2 * ordinaryLength X.phase θ .chi q := Buffer.tau_le X.phase θ hq
    rw [abs_of_nonneg (ordinaryLength_nonneg (prefixSlab h).phase θ .chi q)]
    refine (symbol_value (K₀ := 0) r hq θ).1.trans ?_
    calc _ ≤ 2 * ordinaryLength X.phase θ .chi q * (1/64) ^ r :=
          mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = _ := mul_right_comm _ _ _

/-- `‖f_r(t)‖_{L²(P_t)} ≤ 2K_f²e_r` at every time, with both caps. -/
theorem symbol_section {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => X.f r (t,x) θ) 2 (X.area t v θ) ≤
      ENNReal.ofReal (2 * Kf ^ 2 * X.e r) := by
  refine (h.section_le (symbol_continuous h r θ) ht v θ).trans ?_
  have h₁ : ENNReal.ofReal Kf ^ (1/2:ℝ) ≤ ENNReal.ofReal Kf := by
    have h₂ := ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr h.one_le)
      (show (1/2:ℝ) ≤ 1 by norm_num)
    rwa [ENNReal.rpow_one] at h₂
  refine (mul_le_mul' h₁ (symbol_ray h r v θ)).trans_eq ?_
  rw [← ENNReal.ofReal_mul h.pos.le]
  exact congrArg ENNReal.ofReal (by ring)

/-- The sum of the strong ray norms of `χ, d_Pb, Lb, Bb, d_Pτ` is at most `K_fη`. -/
theorem ordinary_ray : (X.charts.chart θ).faceR v
    (fun q => ordinaryLength X.phase θ .chi q + raySum (prefixSlab h) θ q) ≤
      ENNReal.ofReal (Kf * η) := by
  have hχ := at_angle (continuous_chiLength (prefixSlab h)) θ
  have hi (i : Fin 4) := at_angle (continuous_rayTerm (prefixSlab h) i) θ
  have e : raySum (prefixSlab h) θ = fun q => ordinaryLength X.phase θ .dPb q +
      ordinaryLength X.phase θ .Lb q + ordinaryLength X.phase θ .Bb q +
        ordinaryLength X.phase θ .dPtau q := by
    funext q
    rw [raySum,Fin.sum_univ_four]
    rfl
  rw [e]
  have h₁ := h.ray_add (hi 0) (hi 1) v θ
  have h₂ := h.ray_add ((hi 0).add (hi 1)) (hi 2) v θ
  have h₃ := h.ray_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3) v θ
  have h₄ := h.ray_add hχ ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)) v θ
  refine le_trans (h₄.trans (add_le_add_right (h₃.trans (add_le_add_left (h₂.trans
    (add_le_add_left h₁ _)) _)) _)) (le_trans ?_ (h.rays v θ))
  change X.rayS v θ .chi + (X.rayS v θ .dPb + X.rayS v θ .Lb + X.rayS v θ .Bb +
    X.rayS v θ .dPtau) ≤ _
  generalize X.rayS v θ .chi = x₁
  generalize X.rayS v θ .dPb = x₂
  generalize X.rayS v θ .Lb = x₃
  generalize X.rayS v θ .Bb = x₄
  generalize X.rayS v θ .dPtau = x₅
  generalize X.rayS v θ .Btau = x₆
  calc x₁ + (x₂ + x₃ + x₄ + x₅) ≤ x₁ + (x₂ + x₃ + x₄ + x₅) + x₆ := le_self_add
    _ = x₁ + x₆ + x₅ + x₃ + x₄ + x₂ := by abel

/-- `𝖲(d_Pf_r) ≤ Ce_r` for `C = c₀C_w(1+K₀)K_f`. -/
theorem slope_ray (hθ : AngleBounds X K₀ θ) (hK₀ : 1 ≤ K₀) {c₀ Cw : ℝ}
    (H : SourceConstants h c₀ Cw) : (X.charts.chart θ).faceR v (fun q =>
      X.phase.size q θ (one (X.phase.gradP θ (fun q => X.f r q θ) q))) ≤
        ENNReal.ofReal (c₀ * Cw * (1 + K₀) * Kf * X.e r) := by
  have hc₀ := H.pos
  have hCw := H.pos'
  have hχ := at_angle (continuous_chiLength (prefixSlab h)) θ
  have hw : ContinuousOn (raySum (prefixSlab h) θ) (Icc 0 S ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ => at_angle (continuous_rayTerm (prefixSlab h) i) θ
  have ha : 0 ≤ c₀ * (Cw * (1/64) ^ r) * (1 + K₀) := by positivity
  have h₁ := h.ray_dom (f := fun q => X.phase.size q θ
    (one (X.phase.gradP θ (fun q => X.f r q θ) q))) (hχ.add hw) ha (fun q hq => ?_) v θ
  · refine (h₁.trans (mul_le_mul_right (ordinary_ray h v θ) _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul ha,SignedPrefix.e]
    exact congrArg ENNReal.ofReal (by ring)
  · have hb := prefix_point h hθ hK₀ H r (ϖ := 0) (by simp) hq
    have hx := ordinaryLength_nonneg (prefixSlab h).phase θ .chi q
    have hy := raySum_nonneg (prefixSlab h) θ q
    change _ ≤ _ * |ordinaryLength (prefixSlab h).phase θ .chi q + raySum (prefixSlab h) θ q|
    rw [abs_of_nonneg (X.phase.size_nonneg _),abs_of_nonneg (add_nonneg hx hy),
      prefix_symbol h r θ]
    refine (density_slope C.smooth hb).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hx hy)
    exact mul_le_mul_of_nonneg_right (prefix_factor h H r q).2 (by positivity)

end Curvature.Aggregation.PrefixHeat
