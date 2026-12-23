import Curvature.Optical.Lapse.FixedExterior.Kernel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The exterior slice estimate from spatial derivatives

`st:x3-133:spatial-exterior`. The Gram kernel of `h ↦ ∫ e^{i(t|ξ|+x·ξ+|ξ|ρ)} a h dξ` is an
oscillatory integral in `x`. For distant frequencies one coordinate derivative of the phase
difference is comparable with their distance, and four integrations by parts give the decay
`(1+|ξ'-ξ|)⁻⁴`. Schur's test removes the two radii of the annulus from the constant.
-/

open Finset MeasureTheory Set Manifold
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev Mixed
open Angular (Space Sphere)
open Dispersive (angularD)
open Initial.Cap.Outer (lift)
open Initial.Coercivity (radial)

/-- The closed annulus of frequencies. -/
def annulus (s₀ s₁ : ℝ) : Set Space := {ξ | s₀ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ s₁}

theorem annulus_closed (s₀ s₁ : ℝ) : IsClosed (annulus s₀ s₁) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem annulus_finite (s₀ s₁ : ℝ) : volume (annulus s₀ s₁) < ⊤ :=
  (measure_mono fun _ h => mem_closedBall_zero_iff.mpr h.2).trans_lt
    (measure_closedBall_lt_top (x := (0:Space)) (r := s₁))

/-- The factor `e^{i(t|ξ|+x·ξ+|ξ|ρ(x,ξ̂))} a(x,ξ̂)` of the data. -/
def sliceWave (ρ : Space × Sphere → ℝ) (a : Space × Sphere → ℂ) (t : ℝ) (x ξ : Space) : ℂ :=
  Complex.exp (Complex.I * slicePhase ρ t x ξ) * a (x,radial ξ)

/-- The smooth phase and amplitude of `st:x3-133:spatial-exterior` with the bounds `δ` and `A`. -/
structure SliceData (O : Set Space) (ρ : Space × Sphere → ℝ) (a : Space × Sphere → ℂ)
    (δ A : ℝ) : Prop where
  isOpen : IsOpen O
  phase : ContMDiffOn (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ ρ (O ×ˢ univ)
  amplitude : ContMDiffOn (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ a (O ×ˢ univ)
  phase_le : ∀ γ : MultiIndex 3, 1 ≤ ∑ i, γ i → ∑ i, γ i ≤ 5 → ∀ x ∈ O, ∀ θ : Sphere,
    |derivs axis γ (fun y => ρ (y,θ)) x| +
      ‖angularD (fun ν => derivs axis γ (fun y => ρ (y,ν)) x) θ‖ ≤ δ
  nonneg : 0 ≤ A
  amplitude_le : ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ θ : Sphere,
    eLpNorm (derivs axis γ fun y => a (y,θ)) 2 (volume.restrict O) ≤ ENNReal.ofReal A
  support : ∀ θ : Sphere, closure {x ∈ O | a (x,θ) ≠ 0} ⊆ O

/-- The constant of the Gram kernel. -/
def kernelConstant : ℝ := 16 * (31 * decayConstant + 1)

theorem decayConstant_pos : 0 < decayConstant := by
  rw [decayConstant]
  positivity

theorem kernelConstant_pos : 0 < kernelConstant := by
  have := decayConstant_pos
  rw [kernelConstant]
  positivity

namespace SliceData
variable {O : Set Space} {ρ : Space × Sphere → ℝ} {a : Space × Sphere → ℂ} {δ A : ℝ}

section Words
variable (S : SliceData O ρ a δ A)
include S

theorem word_le (θ : Sphere) (i : Fin 3) {j : ℕ} (hj : j ≤ 4) :
    eLpNorm (directional (List.replicate j (axis i)) fun y => a (y,θ)) 2 (volume.restrict O) ≤
      ENNReal.ofReal A := by
  have hs : ContDiffOn ℝ (4:ℕ) (fun y => a (y,θ)) O :=
    contDiffOn_infty.mp (slice_smooth S.amplitude θ) 4
  have hw := word_index S.isOpen hs (l := List.replicate j i)
    (by rw [List.length_replicate]; exact hj)
  rw [List.map_replicate] at hw
  rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem S.isOpen.measurableSet hw)]
  refine S.amplitude_le _ ?_ θ
  rw [sum_multiplicity,List.length_replicate]
  exact hj

theorem conj_word_le (θ : Sphere) (i : Fin 3) {j : ℕ} (hj : j ≤ 4) :
    eLpNorm (directional (List.replicate j (axis i)) fun y => conj (a (y,θ))) 2
      (volume.restrict O) ≤ ENNReal.ofReal A := by
  have hs : ContDiffOn ℝ (4:ℕ) (fun y => a (y,θ)) O :=
    contDiffOn_infty.mp (slice_smooth S.amplitude θ) 4
  have hw := words_map S.isOpen hs (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    (vs := List.replicate j (axis i)) (by rw [List.length_replicate]; exact hj)
  refine (eLpNorm_congr_norm_ae ?_).trans_le (S.word_le θ i hj)
  refine ae_restrict_of_forall_mem S.isOpen.measurableSet fun x hx => ?_
  have h := hw hx
  change directional _ (fun y => conj (a (y,θ))) x = conj (directional _ _ x) at h
  rw [h,RCLike.norm_conj]

theorem column_le (t : ℝ) (ξ : Space) :
    eLpNorm (fun x => sliceWave ρ a t x ξ) 2 (volume.restrict O) ≤ ENNReal.ofReal A := by
  refine (eLpNorm_congr_norm_ae (.of_forall fun x => ?_)).trans_le
    (S.word_le (radial ξ) 0 (j := 0) (by omega))
  change ‖sliceWave ρ a t x ξ‖ = ‖a (x,radial ξ)‖
  rw [sliceWave,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem row_bounded {x : Space} (hx : x ∈ O) : ∃ c, ∀ θ, ‖a (x,θ)‖ ≤ c := by
  have hc : Continuous fun θ => ‖a (x,θ)‖ :=
    (word_angle S.isOpen S.amplitude [] hx).continuous.norm
  obtain ⟨c,h⟩ := (isCompact_range hc).bddAbove
  exact ⟨c,fun θ => h ⟨θ,rfl⟩⟩

theorem wave_continuous (t : ℝ) :
    ContinuousOn (fun z : Space × Space => sliceWave ρ a t z.1 z.2) (sector O) := by
  have h1 : ContinuousOn (lift ρ) (sector O) := (lift_smoothOn le_rfl S.phase).continuousOn
  have h2 : ContinuousOn (lift a) (sector O) := (lift_smoothOn le_rfl S.amplitude).continuousOn
  have h3 : ContinuousOn (fun z : Space × Space => t * ‖z.2‖ + ⟪z.1,z.2⟫ + ‖z.2‖ * lift ρ z)
      (sector O) := by fun_prop
  exact (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn h3))).mul h2

end Words

section Bound
variable (S : SliceData O ρ a (1/12) A)
include S

/-- Step 3. The Gram kernel decays in the distance of the frequencies. -/
theorem kernel_bound (t : ℝ) (ξ ξ' : Space) :
    ‖∫ x in O, conj (sliceWave ρ a t x ξ) * sliceWave ρ a t x ξ'‖ ≤
      kernelConstant * A^2 * ((1 + ‖ξ' - ξ‖)^4)⁻¹ := by
  have hO := S.isOpen
  have hd := decayConstant_pos
  let Ψ : Space → ℝ := fun x => slicePhase ρ t x ξ' - slicePhase ρ t x ξ
  let B : Space → ℂ := fun x => conj (a (x,radial ξ)) * a (x,radial ξ')
  have he (x : Space) : conj (sliceWave ρ a t x ξ) * sliceWave ρ a t x ξ' =
      Complex.exp (Complex.I * Ψ x) * B x := by
    have h1 : conj (Complex.exp (Complex.I * slicePhase ρ t x ξ)) *
        Complex.exp (Complex.I * slicePhase ρ t x ξ') = Complex.exp (Complex.I * Ψ x) := by
      rw [← Complex.exp_conj,← Complex.exp_add]
      congr 1
      simp only [Ψ,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
      ring
    rw [← h1]
    simp only [sliceWave,B,map_mul]
    ring
  simp only [he]
  have hs (θ : Sphere) : ContDiffOn ℝ (4:ℕ) (fun y => a (y,θ)) O :=
    contDiffOn_infty.mp (slice_smooth S.amplitude θ) 4
  have hc (θ : Sphere) : ContDiffOn ℝ (4:ℕ) (fun y => conj (a (y,θ))) O :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn (hs θ)
  have hB (i : Fin 3) {j : ℕ} (hj : j ≤ 4) := product_integral (μ := volume) (e := axis i) hO
    (hc (radial ξ)) (hs (radial ξ')) S.nonneg (fun _ => S.conj_word_le (radial ξ) i)
    (fun _ => S.word_le (radial ξ') i) hj
  have hA : 0 ≤ A^2 := sq_nonneg A
  have hsmall : ‖∫ x in O, Complex.exp (Complex.I * Ψ x) * B x‖ ≤ A^2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 := (hB 0 (j := 0) (by omega)).2
    rw [pow_zero,one_mul] at h1
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans_le h1
    change ‖Complex.exp (Complex.I * Ψ x) * B x‖ = ‖B x‖
    rw [norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]
  set l := ‖ξ' - ξ‖ with hl
  have hl0 : 0 ≤ l := norm_nonneg _
  rcases le_or_gt l 1 with h1 | h1
  · refine hsmall.trans ?_
    have h2 : (1 + l)^4 ≤ 16 := by
      calc (1 + l)^4 ≤ (1 + 1)^4 := by gcongr
        _ = 16 := by norm_num
    have h3 : 1 ≤ kernelConstant * ((1 + l)^4)⁻¹ := by
      rw [← div_eq_mul_inv,one_le_div (by positivity),kernelConstant]
      nlinarith
    calc A^2 = 1 * A^2 := (one_mul _).symm
      _ ≤ (kernelConstant * ((1 + l)^4)⁻¹) * A^2 := by gcongr
      _ = _ := by ring
  · obtain ⟨i,hi⟩ := large_coordinate (ξ' - ξ)
    have hle : |(ξ' - ξ) i| ≤ l := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ' - ξ) i
    have hw {x : Space} (hx : x ∈ O) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 5) :=
      phase_words hO S.phase S.phase_le t ξ ξ' hx i hj hj'
    have hΨ : ContDiffOn ℝ (5:ℕ) Ψ O := by
      have h2 (η : Space) : ContDiffOn ℝ (5:ℕ) (fun y => slicePhase ρ t y η) O :=
        (contDiff_const.add (contDiff_id.inner ℝ contDiff_const)).contDiffOn.add
          (contDiffOn_const.mul (contDiffOn_infty.mp (slice_smooth S.phase _) 5))
      exact (h2 ξ').sub (h2 ξ)
    have hK := coordinate_decay (B := B) i (d := l) (by linarith) hO
      (by exact_mod_cast hΨ) (fun x hx => ?_) (fun j hj hj' x hx => ?_)
      (by exact_mod_cast (hc (radial ξ)).mul (hs (radial ξ'))) ?_ fun j hj => (hB i hj).1
    · refine hK.trans ?_
      have h2 : ∑ j ∈ range 5, ∫ x in O, ‖directional (List.replicate j (axis i)) B x‖ ≤
          31 * A^2 := by
        calc _ ≤ ∑ j ∈ range 5, 2^j * A^2 := Finset.sum_le_sum fun j hj =>
              (hB i (by have := Finset.mem_range.mp hj; omega)).2
          _ = _ := by
            simp only [Finset.sum_range_succ,Finset.sum_range_zero]
            ring
      have h3 : (l^4)⁻¹ ≤ 16 * ((1 + l)^4)⁻¹ := by
        rw [← div_eq_mul_inv,inv_le_comm₀ (by positivity) (by positivity),inv_div,
          div_le_iff₀ (by norm_num)]
        calc (1 + l)^4 ≤ (l + l)^4 := by gcongr
          _ = _ := by ring
      calc decayConstant * (l^4)⁻¹ * _ ≤
            decayConstant * (16 * ((1 + l)^4)⁻¹) * (31 * A^2) := by gcongr
        _ = 16 * (31 * decayConstant) * A^2 * ((1 + l)^4)⁻¹ := by ring
        _ ≤ _ := by
            rw [kernelConstant]
            gcongr
            linarith
    · have h2 := hw hx le_rfl (by norm_num)
      rw [if_pos rfl] at h2
      change |fderiv ℝ Ψ x (axis i) - _| ≤ _ at h2
      have h3 := abs_sub_abs_le_abs_sub ((ξ' - ξ) i) (fderiv ℝ Ψ x (axis i))
      rw [abs_sub_comm] at h3
      linarith
    · have h2 := hw hx hj hj'
      have h3 := abs_sub_abs_le_abs_sub (directional (List.replicate j (axis i)) Ψ x)
        (if j = 1 then (ξ' - ξ) i else 0)
      have h4 : |if j = 1 then (ξ' - ξ) i else 0| ≤ l := by
        split_ifs
        · exact hle
        · rwa [abs_zero]
      linarith
    · have hsub : {x ∈ O | B x ≠ 0} ⊆ {x ∈ O | a (x,radial ξ') ≠ 0} := fun x hx =>
        ⟨hx.1,fun h => hx.2 (by
          change conj (a (x,radial ξ)) * a (x,radial ξ') = 0
          rw [h,mul_zero])⟩
      exact (closure_mono hsub).trans (S.support (radial ξ'))

end Bound
end SliceData

/-- The integral of the Schur majorant. -/
def bracketIntegral : ℝ := ∫ z : Space, ((1 + ‖z‖)^4)⁻¹

theorem bracket_integrable : Integrable fun z : Space => ((1 + ‖z‖)^4)⁻¹ := by
  have h := integrable_one_add_norm (E := Space) (μ := volume) (r := 4) (by simp; norm_num)
  refine h.congr (.of_forall fun z => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]

theorem bracketIntegral_nonneg : 0 ≤ bracketIntegral := integral_nonneg fun z => by positivity

theorem majorant_integral {c : ℝ} (hc : 0 ≤ c) (D : Set Space) (ξ : Space) :
    ∫⁻ ξ' in D, ENNReal.ofReal (c * ((1 + ‖ξ' - ξ‖)^4)⁻¹) ≤
      ENNReal.ofReal (c * bracketIntegral) := by
  calc _ ≤ ∫⁻ ξ' : Space, ENNReal.ofReal (c * ((1 + ‖ξ' - ξ‖)^4)⁻¹) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z : Space, ENNReal.ofReal (c * ((1 + ‖z‖)^4)⁻¹) :=
      lintegral_sub_right_eq_self (fun z : Space => ENNReal.ofReal (c * ((1 + ‖z‖)^4)⁻¹)) ξ
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (bracket_integrable.const_mul c)
        (.of_forall fun z => by positivity),integral_const_mul,bracketIntegral]

/-- `st:x3-133:spatial-exterior`. The constants do not depend on the open set, the time, the
annulus and the data. The integral converges absolutely at every point of the open set. -/
theorem spatial_exterior : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {O : Set Space} {ρ : Space × Sphere → ℝ} {a : Space × Sphere → ℂ} {A s₀ s₁ : ℝ},
      SliceData O ρ a δ A → 0 < s₀ → s₀ < s₁ → ∀ (t : ℝ) {h : Space → ℂ},
        MemLp h 2 (volume.restrict (annulus s₀ s₁)) →
        (∀ x ∈ O, IntegrableOn (fun ξ => sliceWave ρ a t x ξ * h ξ) (annulus s₀ s₁)) ∧
        eLpNorm (fun x => ∫ ξ in annulus s₀ s₁, sliceWave ρ a t x ξ * h ξ) 2
          (volume.restrict O) ≤
            ENNReal.ofReal (C * A) * eLpNorm h 2 (volume.restrict (annulus s₀ s₁)) := by
  have hk := kernelConstant_pos
  have hb := bracketIntegral_nonneg
  refine ⟨1/12,by norm_num,√(kernelConstant * (bracketIntegral+1)),by positivity,?_⟩
  intro O ρ a A s₀ s₁ S h₀ _ t h hh
  have hO := S.isOpen
  have hD := (annulus_closed s₀ s₁).measurableSet
  haveI : IsFiniteMeasure (volume.restrict (annulus s₀ s₁)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact annulus_finite s₀ s₁⟩
  have hsub : O ×ˢ annulus s₀ s₁ ⊆ sector O := fun z hz =>
    ⟨hz.1,fun h => (h₀.trans_le hz.2.1).ne' (norm_eq_zero.mpr h)⟩
  have hw := (S.wave_continuous t).mono hsub
  constructor
  · intro x hx
    obtain ⟨c,hc⟩ := S.row_bounded hx
    have hm : AEStronglyMeasurable (fun ξ => sliceWave ρ a t x ξ)
        (volume.restrict (annulus s₀ s₁)) :=
      ContinuousOn.aestronglyMeasurable (hw.comp (f := fun ξ => (x,ξ))
        (Continuous.prodMk_right x).continuousOn fun ξ hξ => ⟨hx,hξ⟩) hD
    refine Integrable.bdd_mul (c := c) (hh.integrable one_le_two) hm (.of_forall fun ξ => ?_)
    rw [sliceWave,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact hc _
  · have hm : AEStronglyMeasurable (fun z : Space × Space => sliceWave ρ a t z.1 z.2)
        ((volume.restrict O).prod (volume.restrict (annulus s₀ s₁))) := by
      rw [Measure.prod_restrict]
      exact hw.aestronglyMeasurable (hO.measurableSet.prod hD)
    have hA : 0 ≤ kernelConstant * A^2 := by positivity
    let M : Space × Space → ℝ≥0∞ := fun z =>
      ENNReal.ofReal (kernelConstant * A^2 * ((1 + ‖z.2 - z.1‖)^4)⁻¹)
    have hM : Measurable M := by
      dsimp only [M]
      fun_prop
    have H := gram_bound hm ENNReal.ofReal_ne_top (.of_forall fun ξ => S.column_le t ξ) hM
      (.of_forall fun z => ?_) (B := ENNReal.ofReal (kernelConstant * A^2 * bracketIntegral))
      (.of_forall fun ξ => majorant_integral hA _ ξ) (.of_forall fun ξ' => ?_) hh
    · rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
      refine H.trans ?_
      rw [mul_pow,← ENNReal.ofReal_pow (by have := S.nonneg; positivity)]
      gcongr
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hk.le (sq_nonneg A)]
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (S.kernel_bound t z.1 z.2)
    · simp only [M,norm_sub_rev ξ']
      exact majorant_integral hA _ ξ'

end Curvature.Optical.Lapse.FixedExterior
