import Curvature.Aggregation.AssembledError.CoareaCore

/-!
# Angular coarea without a lower bound for the null lapse

Lemma `st:active-error:assembled:coarea`. The slab is `K × Σ` for a Borel set `K` of times, in
particular `[0,S] × Σ` with `0 ≤ S`, and `LevelSlab.ofSmooth` gives the slab of smooth metrics and a
smooth phase with `b = |∇u|⁻¹ > 0`. The measure `dV₀ = dt dμ_t` is `LevelSlab.flat`, the own norm is
`LevelSlab.faceNorm` of the length of the amplitude, with the value zero on empty levels, and
`moment h = ‖λh‖₂`. The integrand is zero at `ξ = 0`.

If `b ≤ B`, then `‖A_a h‖ ≤ 2π√(2B) ‖a‖_own ‖λh‖`. If moreover `|β| ≤ κ < 1` for `β = b - 1` and if
`‖A_{β^m a} h‖ ≤ Hκ^m` for every `m`, then `‖A_{b^l β^m a} h‖ ≤ (1-κ)⁻¹Hκ^m` for `l ∈ {-1,0,1}`.
`lapse_coarea` treats Borel sections of a complex vector bundle of finite rank with continuous
fibre norms which are bounded in the angle at every point. Continuous sections, in particular
smooth ones, are of this kind. `fixed_lapse_coarea` is the version for a fixed fibre, for instance
for complex scalars.
-/

open Bundle Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (Space Sphere σ)
open Spectral (integrand synthesis synthesis_congr)
open Optical.PhaseSlab.SpectralCap (BorelSection)
open TensorCoarea
open LevelSlab (Slab length length_eq length_measurable BorelLength FixedSection)

/-- The factors `s^l(s-1)^m` are bounded on `|s-1| ≤ κ < 1`. -/
theorem lapse_power_bounded {κ : ℝ} (hκ : κ < 1) (l : ℤ) (m : ℕ) :
    ∃ C, ∀ s : ℝ, |s-1| ≤ κ → |s ^ l * (s-1) ^ m| ≤ C := by
  have hc : ContinuousOn (fun s : ℝ => s ^ l * (s-1) ^ m) (Icc (1-κ) (1+κ)) :=
    (continuousOn_id.zpow₀ l fun s hs => Or.inl
      (by linarith [hs.1] : (0:ℝ) < s).ne').mul ((continuousOn_id.sub continuousOn_const).pow m)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨C,fun s hs => hC s
    ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp hs).2]⟩⟩

variable {K : Set ℝ} {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M] (D : LevelSlab K X M)
    [IsManifold 𝓘(ℝ,X) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem lapse_power_borel (l : ℤ) (m : ℕ) : Measurable fun z : Slab K M × Sphere =>
    D.b z.1 z.2 ^ l * (D.b z.1 z.2 - 1) ^ m :=
  ((lapse_borel D).pow_const l).mul (((lapse_borel D).sub_const 1).pow_const m)

section Bundle

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace W] [BorelSpace W] {V : Slab K M → Type*} [TopologicalSpace (TotalSpace W V)]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)] [FiberBundle W V]
    [VectorBundle ℂ W V] {a : ∀ p : Slab K M, Sphere → V p}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [ChartedSpace X M]
  [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M]
  [FiniteDimensional ℂ W] in
/-- Borel sections may be multiplied by Borel functions which are bounded in the angle. -/
theorem angular_mul (ha : AngularSection W univ a) {c : Slab K M → Sphere → ℝ}
    (hc : Measurable fun z : Slab K M × Sphere => c z.1 z.2) (hb : ∀ p, ∃ C, ∀ θ, |c p θ| ≤ C) :
    AngularSection W univ fun p θ => (c p θ : ℂ) • a p θ where
  borel e _ := by
    have h₁ : Measurable fun z : e.baseSet × ↥(univ : Set Sphere) => (c z.1 z.2 : ℂ) :=
      Complex.measurable_ofReal.comp (hc.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd)))
    refine (congrArg Measurable (funext fun z => ?_)).mpr (h₁.smul (ha.borel e))
    exact (e.continuousLinearEquivAt ℂ z.1.1 z.1.2).map_smul _ _
  bounded p := by
    obtain ⟨C,hC⟩ := hb p
    obtain ⟨A,hA⟩ := ha.bounded p
    refine ⟨C * A,fun θ hθ => ?_⟩
    rw [norm_smul,Complex.norm_real]
    exact mul_le_mul (hC θ) (hA θ hθ) (norm_nonneg _) ((abs_nonneg _).trans (hC θ))

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [ChartedSpace X M]
  [IsManifold 𝓘(ℝ,X) ∞ M] [SecondCountableTopology M] [FiniteDimensional ℂ W]
  [∀ p, NormedSpace ℂ (V p)] [VectorBundle ℂ W V] in
/-- Jointly continuous sections over the slab times the sphere are Borel, and they are bounded in
the angle at every point. -/
theorem angular_continuous [∀ p, NormedSpace ℂ (V p)] [VectorBundle ℂ W V]
    (hV : Continuous fun v : TotalSpace W V => ‖v.2‖)
    (ha : Continuous fun z : Slab K M × Sphere => (⟨z.1,a z.1 z.2⟩ : TotalSpace W V)) :
    AngularSection W univ a where
  borel e _ := by
    have h₁ : Continuous fun z : e.baseSet × ↥(univ : Set Sphere) =>
        (⟨z.1,a z.1 z.2⟩ : TotalSpace W V) :=
      ha.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact (continuous_snd.comp (e.continuousOn.comp_continuous h₁ fun z =>
      e.mem_source.mpr z.1.2)).measurable
  bounded p := by
    have h₁ : Continuous fun θ : Sphere => ‖a p θ‖ :=
      hV.comp (ha.comp (continuous_const.prodMk continuous_id))
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h₁.continuousOn
    exact ⟨C,fun θ hθ => (le_abs_self _).trans (hC θ hθ)⟩

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem angular_amplitude (hV : Continuous fun v : TotalSpace W V => ‖v.2‖)
    (ha : AngularSection W univ a) : CoareaAmplitude D a where
  borel := length_measurable D.slab_measurable
    (norm_borel hV (s := fun p => univ.indicator (a p)) fun e _ => ha.extension .univ e)
  integrable g d p := ha.integrable .univ d D.phase_measurable p
  square g d p := by
    rw [← D.tensorSquare_eq]
    exact ha.point_square .univ d D.phase_measurable p
  output g d := section_norm hV (ha.synthesis_borel .univ d D.phase_measurable)

variable [MeasurableSpace X] [BorelSpace X] {h : Space → ℂ}

/-- Lemma `st:active-error:assembled:coarea`. The datum `h` is in `L¹(dξ)` with `λh` in `L²(dξ)`,
and the null lapse satisfies `0 < b ≤ B`. The outputs are the sections `A_a h` given by absolutely
convergent integrals. -/
theorem lapse_coarea (hV : Continuous fun v : TotalSpace W V => ‖v.2‖)
    (ha : AngularSection W univ a) {B : ℝ} (hB : ∀ t ∈ K, ∀ x θ, D.b (t,x) θ ≤ B)
    (h₁ : Integrable h volume) (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume) :
    (∀ p : Slab K M, Integrable (integrand (D.phase p) (a p) h) volume) ∧
    BorelSection W (fun p : Slab K M => synthesis (D.phase p) (a p) h) ∧
    eLpNorm (fun p : Slab K M => ‖synthesis (D.phase p) (a p) h‖) 2 D.flat ≤
      ENNReal.ofReal (2*π*√(2*B)) * D.faceNorm univ (length a) * moment h ∧
    ∀ κ H : ℝ, κ ∈ Ioo 0 1 → (∀ t ∈ K, ∀ x θ, |D.b (t,x) θ - 1| ≤ κ) →
      D.faceNorm univ (length a) ≠ ⊤ → 0 ≤ H →
      (∀ m : ℕ, eLpNorm (fun p : Slab K M => ‖synthesis (D.phase p)
        (fun θ => (((D.b p θ - 1) ^ m : ℝ) : ℂ) • a p θ) h‖) 2 D.flat ≤
          ENNReal.ofReal (H * κ ^ m)) →
      ∀ m : ℕ, ∀ l ∈ ({-1,0,1} : Set ℤ), eLpNorm (fun p : Slab K M => ‖synthesis (D.phase p)
        (fun θ => ((D.b p θ ^ l * (D.b p θ - 1) ^ m : ℝ) : ℂ) • a p θ) h‖) 2 D.flat ≤
          ENNReal.ofReal ((1-κ)⁻¹ * (H * κ ^ m)) := by
  have h₃ := angular_amplitude D hV ha
  refine ⟨h₃.absolute h₁ h₂,?_,h₃.bound h₁ h₂ hB,fun κ H hκ hβ hf hH h₀ m l hl => ?_⟩
  · obtain ⟨g,d,he,-⟩ := exists_moment h₁ h₂
    simp only [synthesis_congr _ _ he]
    exact ha.synthesis_borel .univ d D.phase_measurable
  · refine coarea_powers (fun l m => angular_amplitude D hV
      (angular_mul ha (lapse_power_borel D l m) fun p => ?_)) h₁ h₂ hκ hβ hf hH (fun m => ?_) m hl
    · obtain ⟨C,hC⟩ := lapse_power_bounded hκ.2 l m
      exact ⟨C,fun θ => hC _ (hβ p.1.1 p.2.1 p.1.2 θ)⟩
    · exact (powerNorm_zero m).trans_le (h₀ m)

end Bundle

section Fixed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V] {a : ℝ × M → Sphere → V}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M]
  [FiniteDimensional ℂ V] in
theorem fixed_mul (ha : FixedSection K univ a) {c : ℝ × M → Sphere → ℝ}
    (hc : Measurable fun z : Slab K M × Sphere => c z.1 z.2)
    (hb : ∀ p : Slab K M, ∃ C, ∀ θ, |c p θ| ≤ C) :
    FixedSection K univ fun p θ => (c p θ : ℂ) • a p θ where
  borel := by
    have h₁ : Measurable fun z : Slab K M × ↥(univ : Set Sphere) => (c z.1 z.2 : ℂ) :=
      Complex.measurable_ofReal.comp (hc.comp (measurable_fst.prodMk
        (measurable_subtype_coe.comp measurable_snd)))
    exact h₁.smul ha.borel
  bounded t ht x := by
    obtain ⟨C,hC⟩ := hb (LevelSlab.point ht x)
    obtain ⟨A,hA⟩ := ha.bounded t ht x
    refine ⟨C * A,fun θ hθ => ?_⟩
    rw [norm_smul,Complex.norm_real]
    exact mul_le_mul (hC θ) (hA θ hθ) (norm_nonneg _) ((abs_nonneg _).trans (hC θ))

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [ChartedSpace X M]
  [IsManifold 𝓘(ℝ,X) ∞ M] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [SecondCountableTopology M] in
/-- Amplitudes which are jointly continuous within the slab times the sphere. -/
theorem fixed_continuous [SecondCountableTopology V]
    (ha : ContinuousOn (fun z : (ℝ × M) × Sphere => a z.1 z.2) ((K ×ˢ univ) ×ˢ univ)) :
    FixedSection K univ a where
  borel := by
    have h₁ : Continuous fun z : Slab K M × ↥(univ : Set Sphere) => a z.1 z.2 :=
      ha.comp_continuous (f := fun z : Slab K M × ↥(univ : Set Sphere) => ((z.1 : ℝ × M),z.2.1))
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) fun z => ⟨z.1.2,z.2.2⟩
    exact h₁.measurable
  bounded t ht x := by
    have h₁ : Continuous fun θ : Sphere => a (t,x) θ :=
      ha.comp_continuous (f := fun θ : Sphere => ((t,x),θ))
        (continuous_const.prodMk continuous_id) fun θ => ⟨⟨ht,mem_univ _⟩,mem_univ _⟩
    exact isCompact_univ.exists_bound_of_continuousOn h₁.continuousOn

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem fixed_amplitude (ha : FixedSection K univ a) :
    CoareaAmplitude D fun p : Slab K M => a p where
  borel := length_measurable D.slab_measurable (ha.extension .univ).norm
  integrable g d p := ha.integrable D .univ d p.2.1 p.1.2
  square g d p := by
    refine (ha.point_square D .univ d p.2.1 p.1.2).trans_eq (congrArg (σ univ * ·) ?_)
    refine lintegral_congr fun θ => ?_
    rw [length_eq (fun p : Slab K M => a p) p θ]
  output g d := (ha.synthesis_measurable D .univ d).norm

variable [MeasurableSpace X] [BorelSpace X] {h : Space → ℂ}

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
/-- The norm on the slab is the norm for `dV₀` on the product of the time axis with `Σ`. -/
theorem norm_flat (f : ℝ × M → V) :
    eLpNorm (fun p : Slab K M => ‖f p‖) 2 D.flat = eLpNorm f 2 D.flatVolume := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  rw [LevelSlab.norm_square,LevelSlab.norm_square,← D.lintegral_flat_eq]
  simp only [enorm_norm]

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace X] [BorelSpace X] in
theorem faceNorm_fixed : D.faceNorm univ (length fun p : Slab K M => a p) =
    D.faceNorm univ fun p θ => ‖a p θ‖ₑ := by
  refine iSup_congr fun v => iSup_congr fun θ => iSup_congr fun _ => congrArg (·^(1/2:ℝ)) ?_
  refine setLIntegral_congr_fun D.time fun t ht => lintegral_congr fun x => ?_
  exact congrArg (·^2) (length_eq (fun p : Slab K M => a p) (LevelSlab.point ht x) θ)

/-- Lemma `st:active-error:assembled:coarea` for amplitudes with values in a fixed fibre, for
instance complex scalars, with the measure `dV₀` on the product of the time axis with `Σ`. -/
theorem fixed_lapse_coarea (ha : FixedSection K univ a) {B : ℝ}
    (hB : ∀ t ∈ K, ∀ x θ, D.b (t,x) θ ≤ B) (h₁ : Integrable h volume)
    (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume) :
    (∀ t ∈ K, ∀ x, Integrable (integrand (D.phase (t,x)) (a (t,x)) h) volume) ∧
    (Measurable fun p : Slab K M => synthesis (D.phase p) (a p) h) ∧
    eLpNorm (fun p => synthesis (D.phase p) (a p) h) 2 D.flatVolume ≤
      ENNReal.ofReal (2*π*√(2*B)) * D.faceNorm univ (fun p θ => ‖a p θ‖ₑ) * moment h ∧
    ∀ κ H : ℝ, κ ∈ Ioo 0 1 → (∀ t ∈ K, ∀ x θ, |D.b (t,x) θ - 1| ≤ κ) →
      D.faceNorm univ (fun p θ => ‖a p θ‖ₑ) ≠ ⊤ → 0 ≤ H →
      (∀ m : ℕ, eLpNorm (fun p => synthesis (D.phase p)
        (fun θ => (((D.b p θ - 1) ^ m : ℝ) : ℂ) • a p θ) h) 2 D.flatVolume ≤
          ENNReal.ofReal (H * κ ^ m)) →
      ∀ m : ℕ, ∀ l ∈ ({-1,0,1} : Set ℤ), eLpNorm (fun p => synthesis (D.phase p)
        (fun θ => ((D.b p θ ^ l * (D.b p θ - 1) ^ m : ℝ) : ℂ) • a p θ) h) 2 D.flatVolume ≤
          ENNReal.ofReal ((1-κ)⁻¹ * (H * κ ^ m)) := by
  have h₃ := fixed_amplitude D ha
  refine ⟨fun t ht x => h₃.absolute h₁ h₂ (LevelSlab.point ht x),?_,?_,
    fun κ H hκ hβ hf hH h₀ m l hl => ?_⟩
  · obtain ⟨g,d,he,-⟩ := exists_moment h₁ h₂
    simp only [synthesis_congr _ _ he]
    exact ha.synthesis_measurable D .univ d
  · rw [← norm_flat D fun p => synthesis (D.phase p) (a p) h,← faceNorm_fixed]
    exact h₃.bound h₁ h₂ hB
  · rw [← faceNorm_fixed] at hf
    rw [← norm_flat D fun p => synthesis (D.phase p)
      (fun θ => ((D.b p θ ^ l * (D.b p θ - 1) ^ m : ℝ) : ℂ) • a p θ) h]
    refine coarea_powers (a := fun p : Slab K M => a p) (fun l m => fixed_amplitude D
      (fixed_mul ha (c := fun p θ => D.b p θ ^ l * (D.b p θ - 1) ^ m) (lapse_power_borel D l m)
        fun p => ?_)) h₁ h₂ hκ hβ hf hH (fun m => ?_) m hl
    · obtain ⟨C,hC⟩ := lapse_power_bounded hκ.2 l m
      exact ⟨C,fun θ => hC _ (hβ p.1.1 p.2.1 p.1.2 θ)⟩
    · exact ((powerNorm_zero m).trans (norm_flat D fun p => synthesis (D.phase p)
        (fun θ => (((D.b p θ - 1) ^ m : ℝ) : ℂ) • a p θ) h)).trans_le (h₀ m)

end Fixed

end Curvature.Aggregation.AssembledError
