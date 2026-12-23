import Curvature.Optical.Lapse.FixedExterior.Decay
import Curvature.Optical.Lapse.FixedExterior.Gram
import Curvature.Optical.Lapse.FixedExterior.Powers
import Curvature.Optical.Lapse.FixedExterior.Slices
import Curvature.TransportCap.Slopes

/-!
# Phase differences and products of amplitudes

Steps 1 and 2 of `st:x3-133:spatial-exterior`. A function `g` on the sphere with
`|g| + |dg| ≤ δ` has a homogeneous extension of degree one with Lipschitz constant `3δ`. This
compares the coordinate derivatives of the difference of two phases with the difference of the
frequencies. The products of two amplitudes are estimated in `L¹` by the Leibniz rule.
-/

open Finset MeasureTheory Set Manifold
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev Mixed
open Angular (Space Sphere)
open Dispersive (angularD)
open Initial.Coercivity (radial)

section Radial

theorem radial_scale (ξ : Space) : ‖ξ‖ • (radial ξ).val = ξ := by
  by_cases h : ξ = 0
  · rw [h,norm_zero,zero_smul]
  · rw [radial,dif_neg h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) ξ

/-- The chord on the smaller sphere is at most the distance of the frequencies. -/
theorem radial_chord {ξ ξ' : Space} (h : ‖ξ‖ ≤ ‖ξ'‖) :
    ‖ξ‖ * ‖(radial ξ').val - (radial ξ).val‖ ≤ ‖ξ' - ξ‖ := by
  have hn (θ : Sphere) : ‖θ.val‖ = 1 := norm_eq_of_mem_sphere θ
  have h1 : ‖ξ' - ξ‖^2 = (‖ξ'‖ - ‖ξ‖)^2 +
      ‖ξ‖ * ‖ξ'‖ * ‖(radial ξ').val - (radial ξ).val‖^2 := by
    have h2 : ⟪ξ',ξ⟫ = ‖ξ'‖ * (‖ξ‖ * ⟪(radial ξ').val,(radial ξ).val⟫) := by
      conv_lhs => rw [← radial_scale ξ,← radial_scale ξ']
      rw [real_inner_smul_left,real_inner_smul_right]
    rw [norm_sub_sq_real,norm_sub_sq_real,h2,hn,hn]
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1,mul_pow]
  have h3 : ‖ξ‖^2 * ‖(radial ξ').val - (radial ξ).val‖^2 ≤
      ‖ξ‖ * ‖ξ'‖ * ‖(radial ξ').val - (radial ξ).val‖^2 := by
    rw [sq ‖ξ‖]
    gcongr
  linarith [sq_nonneg (‖ξ'‖ - ‖ξ‖)]

variable {g : Sphere → ℝ} {δ : ℝ}

private theorem increment_aux (hg : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 1 g)
    (h : ∀ θ, |g θ| + ‖angularD g θ‖ ≤ δ) {ξ ξ' : Space} (hl : ‖ξ‖ ≤ ‖ξ'‖) :
    |‖ξ'‖ * g (radial ξ') - ‖ξ‖ * g (radial ξ)| ≤ 3 * δ * ‖ξ' - ξ‖ := by
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ |g (radial ξ)| + ‖angularD g (radial ξ)‖).trans (h _)
  have h1 : |g (radial ξ')| ≤ δ := by
    linarith [h (radial ξ'),norm_nonneg (angularD g (radial ξ'))]
  have h2 := TransportCap.sphere_increment hg hδ
    (fun θ => (le_add_of_nonneg_left (abs_nonneg _)).trans (h θ)) (radial ξ') (radial ξ)
  have h3 : |‖ξ'‖ - ‖ξ‖| ≤ ‖ξ' - ξ‖ := abs_norm_sub_norm_le _ _
  have h4 := radial_chord hl
  calc |‖ξ'‖ * g (radial ξ') - ‖ξ‖ * g (radial ξ)| =
        |(‖ξ'‖ - ‖ξ‖) * g (radial ξ') + ‖ξ‖ * (g (radial ξ') - g (radial ξ))| := by ring_nf
    _ ≤ |‖ξ'‖ - ‖ξ‖| * |g (radial ξ')| + ‖ξ‖ * |g (radial ξ') - g (radial ξ)| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul,abs_mul,abs_norm]
    _ ≤ ‖ξ' - ξ‖ * δ + ‖ξ‖ * (2 * δ * ‖(radial ξ').val - (radial ξ).val‖) := by gcongr
    _ = ‖ξ' - ξ‖ * δ + 2 * δ * (‖ξ‖ * ‖(radial ξ').val - (radial ξ).val‖) := by ring
    _ ≤ ‖ξ' - ξ‖ * δ + 2 * δ * ‖ξ' - ξ‖ := by gcongr
    _ = _ := by ring

/-- The homogeneous extension of degree one is Lipschitz. -/
theorem radial_increment (hg : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 1 g)
    (h : ∀ θ, |g θ| + ‖angularD g θ‖ ≤ δ) (ξ ξ' : Space) :
    |‖ξ'‖ * g (radial ξ') - ‖ξ‖ * g (radial ξ)| ≤ 3 * δ * ‖ξ' - ξ‖ := by
  rcases le_total ‖ξ‖ ‖ξ'‖ with hl | hl
  · exact increment_aux hg h hl
  · rw [abs_sub_comm,norm_sub_rev]
    exact increment_aux hg h hl

/-- Some coordinate is at least half the length. -/
theorem large_coordinate (z : Space) : ∃ i, ‖z‖/2 ≤ |z i| := by
  by_contra! h
  have h1 := EuclideanSpace.norm_sq_eq z
  have h2 (i : Fin 3) : ‖z i‖^2 ≤ (‖z‖/2)^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i).le 2
  have h3 : ‖z‖^2 ≤ 3 * (‖z‖/2)^2 := by
    rw [h1]
    refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have h4 : ‖z‖ = 0 := by nlinarith [sq_nonneg ‖z‖]
  have h5 := h 0
  rw [h4,zero_div] at h5
  exact absurd (abs_nonneg _) h5.not_ge

end Radial

/-- The phase `t|ξ| + x·ξ + |ξ|ρ(x,ξ̂)`. -/
def slicePhase (ρ : Space × Sphere → ℝ) (t : ℝ) (x ξ : Space) : ℝ :=
  t * ‖ξ‖ + ⟪x,ξ⟫ + ‖ξ‖ * ρ (x,radial ξ)

section Phase
variable {O : Set Space} {ρ : Space × Sphere → ℝ} {δ : ℝ} {x : Space}

theorem affine_first (c : ℝ) (η v : Space) :
    directional [v] (fun y : Space => c + ⟪y,η⟫) = fun _ => ⟪v,η⟫ := by
  funext y
  have h : HasFDerivAt (fun y : Space => c + ⟪y,η⟫) ((innerSL ℝ).flip η) y :=
    ((innerSL ℝ).flip η).hasFDerivAt.const_add c
  change fderiv ℝ (fun y : Space => c + ⟪y,η⟫) y v = _
  rw [h.fderiv]
  rfl

/-- Step 1. The derivatives of the difference of two phases in a coordinate direction. -/
theorem phase_words (hO : IsOpen O)
    (hρ : ContMDiffOn (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ ρ (O ×ˢ univ))
    (h : ∀ γ : MultiIndex 3, 1 ≤ ∑ i, γ i → ∑ i, γ i ≤ 5 → ∀ x ∈ O, ∀ θ : Sphere,
      |derivs axis γ (fun y => ρ (y,θ)) x| +
        ‖angularD (fun ν => derivs axis γ (fun y => ρ (y,ν)) x) θ‖ ≤ δ)
    (t : ℝ) (ξ ξ' : Space) (hx : x ∈ O) (i : Fin 3) {j : ℕ} (h1 : 1 ≤ j) (h5 : j ≤ 5) :
    |directional (List.replicate j (axis i)) (fun y => slicePhase ρ t y ξ' - slicePhase ρ t y ξ) x -
      (if j = 1 then (ξ' - ξ) i else 0)| ≤ 3 * δ * ‖ξ' - ξ‖ := by
  have hs (θ : Sphere) : ContDiffOn ℝ (5:ℕ) (fun y => ρ (y,θ)) O :=
    contDiffOn_infty.mp (slice_smooth hρ θ) 5
  let γ : MultiIndex 3 := multiplicity (List.replicate j i)
  have hγ : ∑ k, γ k = j := by rw [sum_multiplicity,List.length_replicate]
  have hw (θ : Sphere) {y : Space} (hy : y ∈ O) :
      directional (List.replicate j (axis i)) (fun y => ρ (y,θ)) y =
        derivs axis γ (fun y => ρ (y,θ)) y := by
    have h2 := word_index hO (hs θ) (l := List.replicate j i)
      (by rw [List.length_replicate]; exact h5) hy
    rwa [List.map_replicate] at h2
  have hg := radial_increment (g := fun θ => derivs axis γ (fun y => ρ (y,θ)) x)
    ((word_angle hO hρ ((word γ).map axis) hx).of_le (by simp))
    (h γ (hγ ▸ h1) (hγ ▸ h5) x hx) ξ ξ'
  have hd : (fun y => slicePhase ρ t y ξ' - slicePhase ρ t y ξ) = fun y =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t * (‖ξ'‖ - ‖ξ‖) + ⟪y,ξ' - ξ⟫,
          (‖ξ'‖ • ContinuousLinearMap.fst ℝ ℝ ℝ - ‖ξ‖ • ContinuousLinearMap.snd ℝ ℝ ℝ)
            (ρ (y,radial ξ'),ρ (y,radial ξ))) := by
    funext y
    simp only [slicePhase,add_apply,sub_apply,
      smul_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
      smul_eq_mul,inner_sub_right]
    ring
  have hl : (List.replicate j (axis i : Space)).length ≤ 5 := by
    rw [List.length_replicate]; exact h5
  have ha : ContDiffOn ℝ (5:ℕ) (fun y : Space => t * (‖ξ'‖ - ‖ξ‖) + ⟪y,ξ' - ξ⟫) O :=
    (contDiff_const.add (contDiff_id.inner ℝ contDiff_const)).contDiffOn
  have hb : ContDiffOn ℝ (5:ℕ) (fun y =>
      (‖ξ'‖ • ContinuousLinearMap.fst ℝ ℝ ℝ - ‖ξ‖ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ρ (y,radial ξ'),ρ (y,radial ξ))) O :=
    (ContinuousLinearMap.contDiff _).comp_contDiffOn ((hs _).prodMk (hs _))
  have h2 := words_pair hO ha hb
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) hl hx
  have h3 := words_pair hO (hs (radial ξ')) (hs (radial ξ))
    (‖ξ'‖ • ContinuousLinearMap.fst ℝ ℝ ℝ - ‖ξ‖ • ContinuousLinearMap.snd ℝ ℝ ℝ) hl hx
  have h4 : directional (List.replicate j (axis i))
      (fun y : Space => t * (‖ξ'‖ - ‖ξ‖) + ⟪y,ξ' - ξ⟫) x =
      if j = 1 then (ξ' - ξ) i else 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [← replicate_step,affine_first]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [if_pos rfl]
      change ⟪EuclideanSpace.single i (1:ℝ),ξ' - ξ⟫ = (ξ' - ξ) i
      rw [EuclideanSpace.inner_single_left,map_one,one_mul]
    · rw [if_neg (by omega),words_const (by simpa using hm.ne')]
  dsimp only at h2 h3
  rw [hd,h2,h3,h4,hw _ hx,hw _ hx]
  simp only [add_apply,sub_apply,
    smul_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    smul_eq_mul,add_sub_cancel_left]
  exact hg

end Phase

section Amplitude
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} {O : Set V} {f g : V → ℂ} {e : V} {A : ℝ}

/-- The Leibniz rule and Cauchy–Schwarz for the derivatives of a product. -/
theorem product_lintegral (hO : IsOpen O) (hf : ContDiffOn ℝ (4:ℕ) f O)
    (hg : ContDiffOn ℝ (4:ℕ) g O)
    (hF : ∀ j ≤ 4, eLpNorm (directional (List.replicate j e) f) 2 (μ.restrict O) ≤
      ENNReal.ofReal A)
    (hG : ∀ j ≤ 4, eLpNorm (directional (List.replicate j e) g) 2 (μ.restrict O) ≤
      ENNReal.ofReal A) {j : ℕ} (hj : j ≤ 4) :
    ∫⁻ x in O, ‖directional (List.replicate j e) (fun y => f y * g y) x‖ₑ ∂μ ≤
      2^j * (ENNReal.ofReal A * ENNReal.ofReal A) := by
  have hm {u : V → ℂ} (hu : ContDiffOn ℝ (4:ℕ) u O) {i : ℕ} (hi : i ≤ 4) :
      AEStronglyMeasurable (directional (List.replicate i e) u) (μ.restrict O) :=
    (directional_contDiffOn (k := 0) hO hu
      (by rw [List.length_replicate]; omega)).continuousOn.aestronglyMeasurable hO.measurableSet
  calc ∫⁻ x in O, ‖directional (List.replicate j e) (fun y => f y * g y) x‖ₑ ∂μ ≤
        ∫⁻ x in O, ∑ p ∈ antidiagonal j, (j.choose p.1 : ℝ≥0∞) *
          (‖directional (List.replicate p.1 e) f x‖ₑ *
            ‖directional (List.replicate p.2 e) g x‖ₑ) ∂μ := by
        refine setLIntegral_mono' hO.measurableSet fun x hx => ?_
        rw [replicate_mul e hO hf hg hj hx]
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [enorm_mul,enorm_mul]
        gcongr
        rw [← ofReal_norm,Complex.norm_natCast,ENNReal.ofReal_natCast]
    _ = ∑ p ∈ antidiagonal j, (j.choose p.1 : ℝ≥0∞) *
          ∫⁻ x in O, ‖directional (List.replicate p.1 e) f x‖ₑ *
            ‖directional (List.replicate p.2 e) g x‖ₑ ∂μ := by
        have hp (p : ℕ × ℕ) (h : p ∈ antidiagonal j) : p.1 ≤ 4 ∧ p.2 ≤ 4 := by
          have := Finset.mem_antidiagonal.mp h
          omega
        have hq (p : ℕ × ℕ) (h : p ∈ antidiagonal j) : AEMeasurable (fun x =>
            ‖directional (List.replicate p.1 e) f x‖ₑ * ‖directional (List.replicate p.2 e) g x‖ₑ)
            (μ.restrict O) := (hm hf (hp p h).1).enorm.mul (hm hg (hp p h).2).enorm
        rw [lintegral_finsetSum' _ fun p h => (hq p h).const_mul _]
        exact Finset.sum_congr rfl fun p h => lintegral_const_mul'' _ (hq p h)
    _ ≤ ∑ p ∈ antidiagonal j, (j.choose p.1 : ℝ≥0∞) *
          (ENNReal.ofReal A * ENNReal.ofReal A) := by
        refine Finset.sum_le_sum fun p h => ?_
        have := Finset.mem_antidiagonal.mp h
        gcongr
        exact (schwarz (hm hf (by omega)) (hm hg (by omega))).trans
          (mul_le_mul' (hF _ (by omega)) (hG _ (by omega)))
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        have h1 : ∑ p ∈ antidiagonal j, j.choose p.1 = 2^j := by
          have h2 := choose_sum j
          exact_mod_cast h2
        exact_mod_cast h1

theorem product_integral (hO : IsOpen O) (hf : ContDiffOn ℝ (4:ℕ) f O)
    (hg : ContDiffOn ℝ (4:ℕ) g O) (hA : 0 ≤ A)
    (hF : ∀ j ≤ 4, eLpNorm (directional (List.replicate j e) f) 2 (μ.restrict O) ≤
      ENNReal.ofReal A)
    (hG : ∀ j ≤ 4, eLpNorm (directional (List.replicate j e) g) 2 (μ.restrict O) ≤
      ENNReal.ofReal A) {j : ℕ} (hj : j ≤ 4) :
    IntegrableOn (directional (List.replicate j e) fun y => f y * g y) O μ ∧
      ∫ x in O, ‖directional (List.replicate j e) (fun y => f y * g y) x‖ ∂μ ≤ 2^j * A^2 := by
  have h := product_lintegral hO hf hg hF hG hj
  have he : (2:ℝ≥0∞)^j * (ENNReal.ofReal A * ENNReal.ofReal A) = ENNReal.ofReal (2^j * A^2) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow zero_le_two,ENNReal.ofReal_ofNat,
      sq,ENNReal.ofReal_mul hA]
  rw [he] at h
  have hm : AEStronglyMeasurable (directional (List.replicate j e) fun y => f y * g y)
      (μ.restrict O) := (directional_contDiffOn (k := 0) hO (hf.mul hg)
    (by rw [List.length_replicate]; omega)).continuousOn.aestronglyMeasurable hO.measurableSet
  refine ⟨⟨hm,h.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [integral_norm_eq_lintegral_enorm hm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

end Amplitude
end Curvature.Optical.Lapse.FixedExterior
