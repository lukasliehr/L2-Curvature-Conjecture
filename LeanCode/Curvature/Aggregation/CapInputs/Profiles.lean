import Curvature.Aggregation.SpectralData
import Curvature.AngularCutoff.Arcs

/-!
# Radial transforms and arcs for the cap estimates

Items (5) and (25) of Remark `st:aggregation:fixed-boundary:background` and the radial formula in
item (2) of Remark `st:a17-b2-geometry:background`. The integral with phase `iλv` is the inverse
Fourier transform at `v/(2π)`. Annular data with a bounded multiplier satisfy the hypotheses of
Lemma `st:coarea:radial-plancherel`, with explicit bounds. For a list of inputs one null set of
angles suffices for the equality of equivalent inputs and for linearity at every level. On the
sphere a great circle bounds the increment of a `C¹` function.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff FourierTransform InnerProductSpace Manifold Real Topology
noncomputable section

namespace Curvature.Aggregation.CapInputs.Background

open Angular (Space Sphere σ planeAt roundAngle)
open Atoms.FourierScale (kernel ordinary positive integral_rep scaled_inverse norm_sq)
open Coarea.Polar (radial)
open Initial.RadialPlancherel (Multiplier Data extend input weighted profile Z φ mass energy
  profile_apply profile_zero line_integrable input_measurable weighted_measurable)
open Spectral (Datum)

/-! ### The phase `iλv` -/

theorem kernel_phase (r v : ℝ) : Complex.exp (Complex.I * ↑(r * v)) = kernel r v := by
  rw [kernel,mul_comm]

/-- Item (5). For `k` in `L¹` and `L²` the integral `∫ exp(iλv) k(λ) dλ` is the inverse Fourier
transform of `k` at `v/(2π)`, also for the unitary transform of the class of `k`. Its squared norm
is `2π` times that of `k`. -/
theorem line_phase {k : ℝ → ℂ} (h₁ : Integrable k) (h₂ : MemLp k 2) :
    (∀ v : ℝ, Integrable fun r : ℝ => Complex.exp (Complex.I * ↑(r * v)) * k r) ∧
    (∀ v : ℝ, ∫ r : ℝ, Complex.exp (Complex.I * ↑(r * v)) * k r = 𝓕⁻ k (v / (2 * π))) ∧
    ((fun v : ℝ => ∫ r : ℝ, Complex.exp (Complex.I * ↑(r * v)) * k r) =ᵐ[volume]
      fun v => (𝓕⁻ (h₂.toLp k) : Lp ℂ 2 (volume : Measure ℝ)) (v / (2 * π))) ∧
    eLpNorm (fun v : ℝ => ∫ r : ℝ, Complex.exp (Complex.I * ↑(r * v)) * k r) 2 volume ^ 2 =
      ENNReal.ofReal (2 * π) * eLpNorm k 2 volume ^ 2 := by
  simp only [kernel_phase]
  obtain ⟨h3,-,h4⟩ := integral_rep h₁ h₂
  refine ⟨h3,fun v => ?_,h4.symm.trans (scaled_inverse _ .rfl),?_⟩
  · rw [Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun r => ?_)
    have hp : (2:ℝ) * π ≠ 0 := by positivity
    have h5 : 2 * π * ⟪r,v / (2 * π)⟫_ℝ = r * v := by
      rw [Real.inner_apply]
      field_simp
    simp only [h5,kernel,smul_eq_mul]
  · have h5 : eLpNorm (fun v : ℝ => ∫ r : ℝ, kernel r v * k r) 2 volume =
        ‖positive (h₂.toLp k)‖ₑ := by
      rw [Lp.enorm_def]
      exact eLpNorm_congr_ae h4.symm
    have h6 : eLpNorm k 2 volume = ‖h₂.toLp k‖ₑ := (Lp.enorm_toLp h₂).symm
    have hp : (0:ℝ) ≤ 2 * π := by positivity
    rw [h5,h6,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _),norm_sq,ENNReal.ofReal_mul hp]

/-! ### Annular data -/

section Annulus

variable {m : Multiplier} {h g : Space → ℂ}

/-- Item (5). A datum in `L²` on a bounded set `Q` and a radial multiplier bounded by `M` on `Q`
satisfy both hypotheses of the radial Plancherel lemma, with the bounds `M |Q|^(1/2) ‖h‖₂` and
`sup_Q |ξ| M ‖h‖₂`. -/
theorem annulus_data {Q : Set Space} {R M : ℝ} (hR : ∀ ξ ∈ Q, ‖ξ‖ ≤ R) (hm : Measurable m)
    (d : Datum Q h) (hM : ∀ ξ ∈ Q, ‖extend m ‖ξ‖‖ ≤ M) :
    Data m h ∧
    ∫⁻ ξ, ‖input m h ξ‖ₑ ≤ ENNReal.ofReal M * (volume Q ^ (1/2 : ℝ) * eLpNorm h 2 volume) ∧
    eLpNorm (weighted m h) 2 volume ≤
      ENNReal.ofReal R * (ENNReal.ofReal M * eLpNorm h 2 volume) := by
  have hb : Measurable fun ξ : Space => extend m ‖ξ‖ :=
    (Initial.RadialPlancherel.extension hm).1.comp measurable_norm
  obtain ⟨d1,h1⟩ := d.mul hb hM
  have h2 : ∫⁻ ξ, ‖input m h ξ‖ₑ ≤
      ENNReal.ofReal M * (volume Q ^ (1/2 : ℝ) * eLpNorm h 2 volume) := by
    refine d1.mean.trans ((mul_le_mul_right h1 _).trans_eq ?_)
    rw [mul_left_comm]
  have h3 : ∀ ξ, ‖weighted m h ξ‖ ≤ R * ‖input m h ξ‖ := by
    intro ξ
    rw [weighted,norm_smul,norm_norm]
    by_cases hξ : ξ ∈ Q
    · exact mul_le_mul_of_nonneg_right (hR ξ hξ) (norm_nonneg _)
    · rw [show input m h ξ = 0 from d1.off ξ hξ,norm_zero,mul_zero,mul_zero]
  have h4 : eLpNorm (weighted m h) 2 volume ≤
      ENNReal.ofReal R * (ENNReal.ofReal M * eLpNorm h 2 volume) :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall h3) 2).trans (mul_le_mul_right h1 _)
  have h5 : volume Q < ⊤ :=
    (measure_mono fun ξ hξ => mem_closedBall_zero_iff.mpr (hR ξ hξ)).trans_lt
      (measure_closedBall_lt_top (x := (0:Space)) (r := R))
  refine ⟨⟨hm,d.borel,⟨(input_measurable hm d.borel).aestronglyMeasurable,h2.trans_lt ?_⟩,
    (weighted_measurable hm d.borel).aestronglyMeasurable,h4.trans_lt ?_⟩,h2,h4⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h5.ne) d.square.2)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top d.square.2)

private theorem φ_linear (m : Multiplier) (h g : Space → ℂ) (w : Sphere) (a b : ℂ) (r : ℝ) :
    φ m (a • h + b • g) w r = a * φ m h w r + b * φ m g w r := by
  simp only [φ,input,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
  ring

/-- At an angle which is good for two inputs, the radial transform is linear at every level. -/
theorem profile_linear (d : Data m h) (e : Data m g) {w : Sphere} (hw : w ∉ Z m h)
    (hw' : w ∉ Z m g) (a b : ℂ) : w ∉ Z m (a • h + b • g) ∧
      ∀ s, profile m (a • h + b • g) w s = a * profile m h w s + b * profile m g w s := by
  obtain ⟨h1,h2⟩ := d.slice hw
  obtain ⟨h3,h4⟩ := e.slice hw'
  have he : φ m (a • h + b • g) w = fun r => a * φ m h w r + b * φ m g w r :=
    funext (φ_linear m h g w a b)
  have hg : w ∉ Z m (a • h + b • g) := by
    rintro (h5 | h5)
    · refine (((h1.const_mul a).add (h3.const_mul b)).2).ne ?_
      rw [mass,he] at h5
      exact h5
    · have h6 := ((h2.const_mul a).add (h4.const_mul b)).2
      have h7 := Initial.RadialPlancherel.square
        (fun r => a * φ m h w r + b * φ m g w r) radial
      rw [energy,he,← h7] at h5
      exact (ENNReal.pow_lt_top h6).ne h5
  refine ⟨hg,fun s => ?_⟩
  rw [profile_apply hg,profile_apply hw,profile_apply hw',← integral_const_mul,
    ← integral_const_mul,← integral_add ((line_integrable h1 s).const_mul a)
      ((line_integrable h3 s).const_mul b),he]
  exact integral_congr_ae (.of_forall fun r => by ring)

private theorem profile_origin (m : Multiplier) (w : Sphere) :
    w ∉ Z m (0 : Space → ℂ) ∧ ∀ s, profile m (0 : Space → ℂ) w s = 0 := by
  have he : φ m (0 : Space → ℂ) w = fun _ => 0 := by
    funext r
    simp only [φ,input,Pi.zero_apply,mul_zero,smul_zero]
  have hg : w ∉ Z m (0 : Space → ℂ) := by
    rintro (h5 | h5)
    · rw [mass,he] at h5
      simp at h5
    · rw [energy,he] at h5
      simp at h5
  refine ⟨hg,fun s => ?_⟩
  rw [profile_apply hg,he]
  simp

/-- Item (2) of the second remark. For a fixed multiplier and a list of inputs there is one null set
of angles. At every remaining angle all inputs are good, equivalent inputs have equal transforms and
the transform of every linear combination is the combination of the transforms, at every level. -/
theorem common_angles {ι : Type*} [Countable ι] (hm : Measurable m) {h : ι → Space → ℂ}
    (d : ∀ i, Data m (h i)) : ∀ᵐ w ∂σ, (∀ i, w ∉ Z m (h i)) ∧
      (∀ i j, h i =ᵐ[volume] h j → ∀ s, profile m (h i) w s = profile m (h j) w s) ∧
      ∀ (J : Finset ι) (c : ι → ℂ) (s : ℝ),
        profile m (∑ i ∈ J, c i • h i) w s = ∑ i ∈ J, c i * profile m (h i) w s := by
  have h1 : ∀ᵐ w ∂σ, ∀ i, w ∉ Z m (h i) := ae_all_iff.mpr fun i => (d i).good
  have h2 : ∀ᵐ w ∂σ, ∀ i j, h i =ᵐ[volume] h j →
      ∀ s, profile m (h i) w s = profile m (h j) w s := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases he : h i =ᵐ[volume] h j
    · exact ((d i).profile_congr (d j).borel he).mono fun w hw _ => hw
    · exact .of_forall fun w hw => absurd hw he
  filter_upwards [h1,h2] with w hw hw'
  refine ⟨hw,hw',fun J c s => ?_⟩
  classical
  suffices hs : Data m (∑ i ∈ J, c i • h i) ∧ w ∉ Z m (∑ i ∈ J, c i • h i) ∧
      ∀ s, profile m (∑ i ∈ J, c i • h i) w s = ∑ i ∈ J, c i * profile m (h i) w s from
    hs.2.2 s
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨hm,measurable_const,?_,?_⟩,profile_origin m w⟩
    · have he : input m (0 : Space → ℂ) = 0 := by
        funext ξ
        simp only [input,Pi.zero_apply,mul_zero]
      rw [he]
      exact integrable_zero _ _ _
    · have he : weighted m (0 : Space → ℂ) = 0 := by
        funext ξ
        simp only [weighted,input,Pi.zero_apply,mul_zero,smul_zero]
      rw [he]
      exact MemLp.zero
  | insert i J hi ih =>
    obtain ⟨h3,h4,h5⟩ := ih
    have h6 := profile_linear (d i) h3 (hw i) h4 (c i) 1
    have h7 := (d i).combine h3 (c i) 1
    simp only [one_smul,one_mul] at h6 h7
    rw [Finset.sum_insert hi]
    exact ⟨h7,h6.1,fun s => by rw [h6.2,h5,Finset.sum_insert hi]⟩

end Annulus

/-! ### Arcs on the sphere -/

/-- Item (25). The area of the chord balls, with both conventions at radius zero. -/
theorem sphere_area (ν : Sphere) :
    (∀ r : ℝ, 0 < r → r ≤ 2 → σ (ball ν r) = ENNReal.ofReal (π * r ^ 2) ∧
      σ (closedBall ν r) = ENNReal.ofReal (π * r ^ 2)) ∧
    ball ν 0 = ∅ ∧ σ (closedBall ν 0) = 0 := by
  refine ⟨fun r h0 h2 => ?_,ball_zero,?_⟩
  · have h := Initial.RoundCaps.area ν h0.le
    rwa [min_eq_left h2] at h
  · rw [(Initial.RoundCaps.area ν le_rfl).2]
    simp

/-- Item (25). Two points at chord distance `r` are joined by a great circle of unit speed, whose
length `θ` satisfies `r = 2 sin(θ/2)` and `θ ≤ π r/2`. This includes antipodes. -/
theorem sphere_arc (ν w : Sphere) :
    ‖w.val - ν.val‖ = 2 * Real.sin (roundAngle ν w / 2) ∧
    roundAngle ν w ≤ π * ‖w.val - ν.val‖ / 2 ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ π / 2 → 2 / π * x ≤ Real.sin x) ∧
    ∃ (e : planeAt ν) (c : ℝ → Sphere), ‖e‖ = 1 ∧
      (∀ t, (c t).val = Real.cos t • ν.val + Real.sin t • e.val) ∧
      c 0 = ν ∧ c (roundAngle ν w) = w ∧ ContDiff ℝ ∞ (fun t => (c t).val) ∧
      (∀ t, ‖deriv (fun s => (c s).val) t‖ = 1) ∧
      Angular.roundLength c 0 (roundAngle ν w) = roundAngle ν w := by
  obtain ⟨-,h1,e,c,h2,h3,h4,h5,h6,h7,h8,-⟩ := AngularCutoff.Arcs.arcs ν w
  refine ⟨?_,h1,fun x h0 hx => Real.mul_le_sin h0 hx,e,c,h2,h3,h4,h5,h6,h7,h8⟩
  rw [norm_sub_rev]
  exact Angular.chord_eq ν w

/-- Item (25). A `C¹` function on the sphere with values in a finite-dimensional space, whose round
derivative is bounded by `M`, varies by at most `M θ` between two points. -/
theorem sphere_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Sphere → E} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) 1 f) {M : ℝ}
    (hM : ∀ w, ‖Initial.RoundCaps.differential f w‖ ≤ M) (ν w : Sphere) :
    ‖f w - f ν‖ ≤ M * roundAngle ν w ∧ (w = ν → f w - f ν = 0) :=
  ⟨Initial.RoundCaps.increment hf hM ν w,fun h => by rw [h,sub_self]⟩

end Curvature.Aggregation.CapInputs.Background
