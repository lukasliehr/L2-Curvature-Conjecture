import Curvature.Optical.Lapse.FixedExterior.Powers
import Curvature.Optical.Lapse.FixedExterior.Joint
import Curvature.Optical.Lapse.FixedExterior.Shells

/-!
# The slice estimate for the amplitudes of the fixed exterior cutoff

The coordinate part of `st:lapse:fixed-exterior:bound`. On one slice the amplitude is
`a = q c β^m w`. The product formula assigns each of at most four derivatives to one of the four
factors, which cost `B`, `16 K R^{-3/2} E_R`, `C_K κ^m` and `K` on the shell of radius `R`. The
square sum over the shells is at most a constant times `(κ^m η)²`, and `η₀` makes the phase
derivatives small enough for the spatial-derivative estimate.
-/

open Finset Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev Mixed
open Angular (Space Sphere planeAt)
open Dispersive (angularD)

/-- The ratio `κ = 1/64`. -/
abbrev ratio : ℝ := 1/64

/-- The fields on one slice of the exterior chart: the phase remainder `ρ`, the wave operator `c`,
the defect `β` and one frame component `w`, with their bounds on the dyadic shells. -/
structure SliceFields (K R₀ : ℝ) (E : ℤ → ℝ) (ρ c β w : Space × Sphere → ℝ) : Prop where
  phase : JointOn (outside R₀) ρ
  wave : JointOn (outside R₀) c
  defect : JointOn (outside R₀) β
  weight : JointOn (outside R₀) w
  defect_le : ∀ x ∈ outside R₀, ∀ θ, |β (x,θ)| ≤ ratio/2
  phase_le : ∀ γ : MultiIndex 3, 1 ≤ ∑ i, γ i → ∑ i, γ i ≤ 5 → ∀ j : ℤ, ∀ x ∈ outside R₀,
    x ∈ shell j → ∀ θ, |derivs axis γ (fun y => ρ (y,θ)) x| ≤
      K * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  angular_le : ∀ γ : MultiIndex 3, 1 ≤ ∑ i, γ i → ∑ i, γ i ≤ 5 → ∀ j : ℤ, ∀ x ∈ outside R₀,
    x ∈ shell j → ∀ θ, ‖derivs axis γ (fun y => angularD (fun ν => ρ (y,ν)) θ) x‖ ≤
      K * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  wave_le : ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ j : ℤ, ∀ x ∈ outside R₀,
    x ∈ shell j → ∀ θ, |derivs axis γ (fun y => c (y,θ)) x| ≤
      K * ((2:ℝ)^j)^(-(3/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  defect_derivs : ∀ γ : MultiIndex 3, 1 ≤ ∑ i, γ i → ∑ i, γ i ≤ 4 → ∀ x ∈ outside R₀, ∀ θ,
    |derivs axis γ (fun y => β (y,θ)) x| ≤ K
  weight_le : ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside R₀, ∀ θ,
    |derivs axis γ (fun y => w (y,θ)) x| ≤ K

/-- The cutoff on the exterior chart. -/
structure SliceCutoff (B R₀ R₁ : ℝ) (q : Space → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ q (outside R₀)
  support : ∀ x ∈ outside R₀, q x ≠ 0 → 2 * R₁ ≤ ‖x‖
  bound : ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside R₀, ‖derivs axis γ q x‖ ≤ B

/-- The amplitude `q c β^m w` on one slice. -/
def amplitude (q : Space → ℂ) (c β w : Space × Sphere → ℝ) (m : ℕ) (z : Space × Sphere) : ℂ :=
  q z.1 * (c z : ℂ) * ((β z^m : ℝ) : ℂ) * (w z : ℂ)

theorem radius_power {R s : ℝ} (hR : 1/2 ≤ R) (hs : 0 ≤ s) {n : ℕ} (hn : s ≤ n) :
    R^(-s) ≤ 2^n := by
  have hR₀ : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have h1 : R⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hR₀ two_pos]
    simpa using hR
  calc R^(-s) = (R⁻¹)^s := by rw [Real.rpow_neg hR₀.le,Real.inv_rpow hR₀.le]
    _ ≤ 2^s := Real.rpow_le_rpow (inv_nonneg.mpr hR₀.le) h1 hs
    _ ≤ 2^(n:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hn
    _ = 2^n := Real.rpow_natCast 2 n

section Estimate
variable {K B C R₀ R₁ η : ℝ} {E : ℤ → ℝ} {ρ c β w : Space × Sphere → ℝ} {q : Space → ℂ}
    (f : SliceFields K R₀ E ρ c β w)

private theorem real_word {g : Space → ℝ} (hg : ContDiffOn ℝ 4 g (outside R₀)) {D : ℝ} {x : Space}
    (hx : x ∈ outside R₀) (h : ∀ ν : MultiIndex 3, ∑ i, ν i ≤ 4 → |derivs axis ν g x| ≤ D)
    {l : List (Fin 3)} (hl : l.length ≤ 4) :
    ‖directional (l.map axis) (fun y => (g y : ℂ)) x‖ ≤ D := by
  have h1 := words_map (outside_open R₀) (k := 4) hg Complex.ofRealCLM (vs := l.map axis)
    (by simpa using hl) hx
  dsimp only at h1
  change ‖directional (l.map axis) (fun y => Complex.ofRealCLM (g y)) x‖ ≤ D
  rw [h1,Complex.ofRealCLM_apply,Complex.norm_real]
  exact word_bound (outside_open R₀) (k := 4) hg hx (a := 0)
    (fun ν _ hν => h ν hν) (Nat.zero_le _) hl

include f

/-- The derivatives of the amplitude on one shell. -/
theorem amplitude_shell (hK : 1 ≤ K) (hR₀ : 1 ≤ R₀) (hE : Envelope R₀ (K*η) E)
    (hq : SliceCutoff B R₀ R₁ q)
    (hC : ∀ {U : Set Space} {b : Space → ℝ}, IsOpen U → ContDiffOn ℝ 4 b U →
      (∀ x ∈ U, |b x| ≤ (1/64)/2) →
      (∀ ν : MultiIndex 3, 1 ≤ ∑ i, ν i → ∑ i, ν i ≤ 4 → ∀ x ∈ U, |derivs axis ν b x| ≤ K) →
      ∀ (m : ℕ) (γ : MultiIndex 3), ∑ i, γ i ≤ 4 → ∀ x ∈ U,
        |derivs axis γ (fun y => b y^m) x| ≤ C * (1/64)^m)
    (m : ℕ) {γ : MultiIndex 3} (hγ : ∑ i, γ i ≤ 4) (θ : Sphere) {j : ℤ} {x : Space}
    (hx : x ∈ outside R₀) (hj : x ∈ shell j) :
    ‖derivs axis γ (fun y => amplitude q c β w m (y,θ)) x‖ ≤
      (4096 * B * K^2 * C * ratio^m) * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j := by
  have ho := outside_open R₀
  have hr := shell_radius hx hj
  have hr₁ : 1/2 ≤ (2:ℝ)^j := by linarith
  have hr₀ : 0 < (2:ℝ)^j := by positivity
  have hEj := hE.nonneg j hr
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have four {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Space → F}
      (h : ContDiffOn ℝ ∞ g (outside R₀)) : ContDiffOn ℝ (4:ℕ) g (outside R₀) :=
    contDiffOn_infty.mp h 4
  have hc := four (f.wave.at_angle θ)
  have hβ := four (f.defect.at_angle θ)
  have hw := four (f.weight.at_angle θ)
  let g : Fin 4 → Space → ℂ := ![q,fun y => (c (y,θ) : ℂ),
    fun y => ((β (y,θ)^m : ℝ) : ℂ),fun y => (w (y,θ) : ℂ)]
  let b : Fin 4 → ℝ := ![B,16 * K * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j,C * ratio^m,K]
  have cast {h : Space → ℝ} (hh : ContDiffOn ℝ (4:ℕ) h (outside R₀)) :
      ContDiffOn ℝ (4:ℕ) (fun y => (h y : ℂ)) (outside R₀) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hh
  have hg : ∀ a, ContDiffOn ℝ (4:ℕ) (g a) (outside R₀) := by
    intro a
    fin_cases a
    · exact four hq.smooth
    · exact cast hc
    · exact cast (hβ.pow m)
    · exact cast hw
  have hb (l : List (Fin 3)) (hl : l.length ≤ 4) (a : Fin 4) :
      ‖directional (l.map axis) (g a) x‖ ≤ b a := by
    fin_cases a
    · exact word_bound ho (four hq.smooth) hx (a := 0) (fun ν _ hν => hq.bound ν hν x hx)
        (Nat.zero_le _) hl
    · refine real_word hc hx (fun ν hν => (f.wave_le ν hν j x hx hj θ).trans ?_) hl
      have h1 : ((2:ℝ)^j)^(-((∑ i, ν i : ℕ):ℝ)) ≤ 2^4 :=
        radius_power hr₁ (Nat.cast_nonneg _) (by exact_mod_cast hν)
      have h2 : 0 ≤ ((2:ℝ)^j)^(-(3/2:ℝ)) := Real.rpow_nonneg hr₀.le _
      rw [sub_eq_add_neg,Real.rpow_add hr₀]
      calc K * (((2:ℝ)^j)^(-(3/2:ℝ)) * ((2:ℝ)^j)^(-((∑ i, ν i : ℕ):ℝ))) * E j
          ≤ K * (((2:ℝ)^j)^(-(3/2:ℝ)) * 2^4) * E j := by gcongr
        _ = 16 * K * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j := by ring
    · exact real_word (hβ.pow m) hx (fun ν hν => hC ho hβ (fun y hy => f.defect_le y hy θ)
        (fun ν h1 h2 y hy => f.defect_derivs ν h1 h2 y hy θ) m ν hν x hx) hl
    · exact real_word hw hx (fun ν hν => f.weight_le ν hν x hx θ) hl
  have hp : (fun y => amplitude q c β w m (y,θ)) = fun y => ∏ a, g a y := by
    funext y
    rw [Fin.prod_univ_four]
    rfl
  have hl : (word γ).length ≤ 4 := (word_length γ).trans_le hγ
  have h1 := word_product ho hg hl (word γ).get hx
  dsimp only at h1
  rw [List.ofFn_get] at h1
  rw [hp,derivs_word,h1]
  have hbn : 0 ≤ ∏ a, b a :=
    Finset.prod_nonneg fun a _ => (norm_nonneg _).trans (hb [] (Nat.zero_le _) a)
  calc ‖∑ σ : Fin (word γ).length → Fin 4,
        ∏ a, directional ((letters (word γ).get σ a).map axis) (g a) x‖
      ≤ ∑ _σ : Fin (word γ).length → Fin 4, ∏ a, b a := by
        refine norm_sum_le_of_le _ fun σ _ => ?_
        rw [norm_prod]
        exact Finset.prod_le_prod (fun a _ => norm_nonneg _) fun a _ =>
          hb _ ((letters_length_le _ σ a).trans hl) a
    _ = 4^(word γ).length * ∏ a, b a := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
          nsmul_eq_mul]
        norm_num
    _ ≤ 4^4 * ∏ a, b a :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hbn
    _ = (4096 * B * K^2 * C * ratio^m) * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j := by
        rw [Fin.prod_univ_four]
        change 4^4 * (B * (16 * K * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j) * (C * ratio^m) * K) = _
        ring

/-- The phase derivatives are at most `128 K² η`. -/
theorem phase_small (hK : 1 ≤ K) (hη : 0 ≤ η) (hR₀ : 1 ≤ R₀) (hE : Envelope R₀ (K*η) E)
    {γ : MultiIndex 3} (h₁ : 1 ≤ ∑ i, γ i) (h₅ : ∑ i, γ i ≤ 5) {x : Space}
    (hx : x ∈ outside R₀) (θ : Sphere) : |derivs axis γ (fun y => ρ (y,θ)) x| +
      ‖angularD (fun ν => derivs axis γ (fun y => ρ (y,ν)) x) θ‖ ≤ 128 * K^2 * η := by
  obtain ⟨j,hj⟩ := shell_exists (outside_pos hR₀ hx)
  have hr := shell_radius hx hj
  have hr₁ : 1/2 ≤ (2:ℝ)^j := by linarith
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hc : angularD (fun ν => derivs axis γ (fun y => ρ (y,ν)) x) θ =
      derivs axis γ (fun y => angularD (fun ν => ρ (y,ν)) θ) x := by
    simp only [derivs_word]
    exact angularD_commute (outside_open R₀) f.phase _ hx θ
  have hb : K * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E j ≤ 64 * K^2 * η := by
    have h1 : ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) ≤ 2^6 := by
      have h2 : -(1/2:ℝ) - (∑ i, γ i : ℕ) = -(1/2 + ((∑ i, γ i : ℕ):ℝ)) := by ring
      rw [h2]
      refine radius_power hr₁ (by positivity) ?_
      have h3 : ((∑ i, γ i : ℕ):ℝ) ≤ 5 := by exact_mod_cast h₅
      push_cast at h3 ⊢
      linarith
    calc K * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E j ≤ K * 2^6 * (K * η) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hK₀) (hE.le (by positivity) hr)
            (hE.nonneg j hr) (by positivity)
      _ = 64 * K^2 * η := by ring
  rw [hc]
  have h1 := (f.phase_le γ h₁ h₅ j x hx hj θ).trans hb
  have h2 := (f.angular_le γ h₁ h₅ j x hx hj θ).trans hb
  linarith

end Estimate

/-- The hypotheses of the spatial-derivative estimate for the phase remainder and the amplitude. -/
theorem slice_data {K B δ : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {R₀ R₁ η : ℝ} {E : ℤ → ℝ}
      {ρ c β w : Space × Sphere → ℝ} {q : Space → ℂ}, 1 ≤ R₀ → 2 * R₀ < R₁ → 0 < η → η ≤ η₀ →
      Envelope R₀ (K*η) E → SliceFields K R₀ E ρ c β w → SliceCutoff B R₀ R₁ q → ∀ m : ℕ,
        SliceData (outside R₀) ρ (amplitude q c β w m) δ (C * η * ratio^m) := by
  obtain ⟨C,hC,hp⟩ := small_powers (d := 3) hK
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hs := shellConstant_nonneg
  refine ⟨δ / (128 * K^2),by positivity,(shellConstant+1) * (4096 * B * K^2 * C) * K,
    by positivity,?_⟩
  intro R₀ R₁ η E ρ c β w q hR₀ hR₁ hη hη₀ hE f hq m
  have smooth_cast {h : Space × Sphere → ℝ} (hh : JointOn (outside R₀) h) :
      JointOn (outside R₀) fun z => (h z : ℂ) := hh.post Complex.ofRealCLM.contDiff
  refine ⟨outside_open R₀,f.phase,?_,?_,by positivity,?_,?_⟩
  · exact (((jointOn_base hq.smooth).mul (smooth_cast f.wave)).mul
      (smooth_cast (f.defect.pow m))).mul (smooth_cast f.weight)
  · intro γ h₁ h₅ x hx θ
    refine (phase_small f hK hη.le hR₀ hE h₁ h₅ hx θ).trans ?_
    have h1 := (le_div_iff₀ (by positivity)).mp hη₀
    linarith
  · intro γ hγ θ
    refine (hE.norm_le hR₀ (L := 4096 * B * K^2 * C * ratio^m) (by positivity) (by positivity)
      fun j x hx hj => amplitude_shell f hK hR₀ hE hq hp m hγ θ hx hj).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc shellConstant * (4096 * B * K^2 * C * ratio^m) * (K * η)
        ≤ (shellConstant+1) * (4096 * B * K^2 * C * ratio^m) * (K * η) := by
          gcongr
          linarith
      _ = (shellConstant+1) * (4096 * B * K^2 * C) * K * η * ratio^m := by ring
  · intro θ
    have hsub : {x ∈ outside R₀ | amplitude q c β w m (x,θ) ≠ 0} ⊆ {x : Space | 2 * R₁ ≤ ‖x‖} :=
      fun x hx => hq.support x hx.1 fun h0 => hx.2 (by simp [amplitude,h0])
    refine (closure_minimal hsub (isClosed_le continuous_const continuous_norm)).trans
      fun x hx => ?_
    have h1 : 2 * R₁ ≤ ‖x‖ := hx
    change R₀ < ‖x‖
    linarith

/-- The slice estimate for the amplitudes `q c β^m w`. -/
theorem slice_bound {K B : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {R₀ R₁ η : ℝ} {E : ℤ → ℝ}
      {ρ c β w : Space × Sphere → ℝ} {q : Space → ℂ}, 1 ≤ R₀ → 2 * R₀ < R₁ → 0 < η → η ≤ η₀ →
      Envelope R₀ (K*η) E → SliceFields K R₀ E ρ c β w → SliceCutoff B R₀ R₁ q → ∀ (m : ℕ)
      {s₀ s₁ : ℝ}, 0 < s₀ → s₀ < s₁ → ∀ (t : ℝ) {h : Space → ℂ},
      MemLp h 2 (volume.restrict (annulus s₀ s₁)) →
        eLpNorm (fun x => ∫ ξ in annulus s₀ s₁, sliceWave ρ (amplitude q c β w m) t x ξ * h ξ) 2
          (volume.restrict (outside R₀)) ≤ ENNReal.ofReal (C * η * ratio^m) *
            eLpNorm h 2 (volume.restrict (annulus s₀ s₁)) := by
  obtain ⟨δ,hδ,C₁,hC₁,h₁⟩ := spatial_exterior
  obtain ⟨η₀,hη₀,C₂,hC₂,h₂⟩ := slice_data hK hB hδ
  refine ⟨η₀,hη₀,C₁*C₂,by positivity,?_⟩
  intro R₀ R₁ η E ρ c β w q hR₀ hR₁ hη hη' hE f hq m s₀ s₁ hs₀ hs t h hh
  refine (h₁ (h₂ hR₀ hR₁ hη hη' hE f hq m) hs₀ hs t hh).2.trans (le_of_eq ?_)
  rw [show C₁ * (C₂ * η * ratio^m) = C₁ * C₂ * η * ratio^m by ring]

end Curvature.Optical.Lapse.FixedExterior
