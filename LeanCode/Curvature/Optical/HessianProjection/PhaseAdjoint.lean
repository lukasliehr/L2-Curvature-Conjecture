import Curvature.Measure.Coarea.Parts
import Curvature.Optical.HessianProjection.PhaseOperator
import Curvature.Optical.PhaseSlab.Faces
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The adjoint of the U phase derivative

Lemma `st:PIV-B2:adjoint`. The phase satisfies `U(Φ) = -λb⁻¹h`. For `H ∈ C¹(Ω;ℂ)` whose restriction
to a slice has compact support in `Ω ∩ Σ_t`, the zero extensions of `H` and `𝓑_U H` have the same
integral against `e^{iΦ} n dμ_Σ`, and all integrals converge absolutely. If both extensions are
integrable for `dμ₄ = n dt dμ_Σ`, the identity holds on the slab.
-/

open Filter Set Module Manifold IsManifold Function MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Slab (side coord)
open Chart (Form Lin)

section Phase

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {θ θ' : A} {p : ℝ × M}

/-- `e^{iΦ}` -/
def phaseFactor (θ θ' : A) (l l' : ℝ) (p : ℝ × M) : ℂ :=
  Complex.exp (Complex.I * (Φ P p θ θ' l l' : ℝ))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem phaseFactor_norm (θ θ' : A) (l l' : ℝ) (p : ℝ × M) : ‖phaseFactor P θ θ' l l' p‖ = 1 := by
  rw [phaseFactor,mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

variable (hθ : θ ∈ O) (hθ' : θ' ∈ O) (l l' : ℝ)
include hθ hθ'

theorem smooth_Φ : SmoothFunction J E fun q => Φ P q θ θ' l l' := fun χ hχ =>
  (contDiffOn_const.mul (smooth_phase P hθ χ hχ)).sub
    (contDiffOn_const.mul (smooth_phase P hθ' χ hχ))

theorem smooth_factor : SmoothFunction J E (phaseFactor P θ θ' l l') := fun χ hχ =>
  (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (smooth_Φ P hθ hθ' l l' χ hχ))).cexp

variable (hp : p.1 ∈ J.carrier)
include hp

/-- `U(Φ) = -λ b⁻¹ h`. -/
theorem phase_U : diff J (fun q => Φ P q θ θ' l l') p ((0:ℝ),U P p θ θ') =
    -(l * (P.b p θ)⁻¹ * sinSq P p θ θ') := by
  have hs : p ∈ space J M := ⟨hp,mem_univ _⟩
  have h₁ := (regular_of_smooth (smooth_phase P hθ) 1 (space J M)).hasDiff relOpen_space hs le_rfl
  have h₂ := (regular_of_smooth (smooth_phase P hθ') 1 (space J M)).hasDiff relOpen_space hs le_rfl
  have h₃ : diff J (fun q => Φ P q θ θ' l l') p =
      l • diff J (P.phase θ) p - l' • diff J (P.phase θ') p :=
    diff_of_has hp ((h₁.const_mul l).sub (h₂.const_mul l'))
  have h₄ (ν : A) (hν : ν ∈ O) : diff J (P.phase ν) p ((0:ℝ),U P p θ θ') =
      -((P.b p ν)⁻¹ * D.slice p (PhaseSlab.normal P p ν) (U P p θ θ')) :=
    (diff_slice (smooth_phase P hν) hp D _).trans (covector P hp hν _).1
  obtain ⟨a₁,-,a₃,-⟩ := angle_pairings P hp hθ hθ'
  rw [slice_symm D hp] at a₁ a₃
  rw [h₃,sub_apply,smul_apply,smul_apply,h₄ θ hθ,h₄ θ' hθ',a₁,a₃]
  simp only [smul_eq_mul]
  ring

/-- `U(e^{iΦ}) = -iλ b⁻¹ h e^{iΦ}`. -/
theorem factor_U : diff J (phaseFactor P θ θ' l l') p ((0:ℝ),U P p θ θ') =
    -(Complex.I * (l * (P.b p θ)⁻¹ * sinSq P p θ θ' : ℝ)) * phaseFactor P θ θ' l l' p := by
  have hs : p ∈ space J M := ⟨hp,mem_univ _⟩
  have h₁ := (regular_of_smooth (smooth_Φ P hθ hθ' l l') 1 (space J M)).hasDiff
    relOpen_space hs le_rfl
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt _ h₁).const_mul Complex.I
  have h₃ := diff_of_has (f := phaseFactor P θ θ' l l') hp h₂.cexp
  have hx : p.2 ∈ (preferred (E := E) p).source := preferred_source p
  rw [h₃]
  change Complex.exp (Complex.I * ((coord (preferred (E := E) p) (fun q => Φ P q θ θ' l l')
    (coords (preferred p) p) : ℝ) : ℂ)) * (Complex.I *
      ((diff J (fun q => Φ P q θ θ' l l') p ((0:ℝ),U P p θ θ') : ℝ) : ℂ)) = _
  rw [coord_apply hx,phase_U P hθ hθ' l l' hp,phaseFactor]
  push_cast
  ring

end Phase

section Slices

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {θ θ' : A} {l : ℝ} {t : ℝ}
    {Ω : Set (ℝ × M)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × M → F}

omit [ChartedSpace E M] in
/-- The part of `Ω` in a slice is open. -/
theorem RelOpen.slice_open (hΩ : RelOpen J Ω) (ht : t ∈ J.carrier) :
    IsOpen {x : M | (t,x) ∈ Ω} := by
  obtain ⟨W,hW,rfl⟩ := hΩ
  have he : {x : M | (t,x) ∈ space J M ∩ W} = (fun x : M => (t,x)) ⁻¹' W :=
    Set.ext fun x => ⟨fun h => h.2,fun h => ⟨⟨ht,mem_univ _⟩,h⟩⟩
  rw [he]
  exact hW.preimage (Continuous.prodMk_right t)

omit [FiniteDimensional ℝ E] in
/-- The zero extension of a `C¹` function with compact support in `Ω ∩ Σ_t`. -/
theorem zero_extension [T2Space M] (hΩ : RelOpen J Ω) (ht : t ∈ J.carrier)
    (hf : RegularOn E J 1 f Ω) (hc : HasCompactSupport fun x : {x : M // (t,x) ∈ Ω} => f (t,x)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) 1 (fun x => Ω.indicator f (t,x)) ∧
      HasCompactSupport (fun x => Ω.indicator f (t,x)) ∧
      (∀ x, (t,x) ∈ Ω → ∀ v : E, mvfderiv 𝓘(ℝ,E) (fun x => Ω.indicator f (t,x)) x v =
        diff J f (t,x) ((0:ℝ),v)) ∧
      ∀ x, (t,x) ∉ Ω → mvfderiv 𝓘(ℝ,E) (fun x => Ω.indicator f (t,x)) x = 0 := by
  let K : Set M := Subtype.val '' tsupport fun x : {x : M // (t,x) ∈ Ω} => f (t,x)
  have hK : IsCompact K := hc.isCompact.image continuous_subtype_val
  have hz (x : M) (hx : x ∉ K) : Ω.indicator f (t,x) = 0 := by
    by_cases h : (t,x) ∈ Ω
    · rw [indicator_of_mem h]
      by_contra hn
      exact hx ⟨⟨x,h⟩,subset_tsupport _ hn,rfl⟩
    · exact indicator_of_notMem h _
  have hn (x : M) (h : (t,x) ∈ Ω) : (fun x => Ω.indicator f (t,x)) =ᶠ[𝓝 x] fun x => f (t,x) := by
    filter_upwards [(hΩ.slice_open ht).mem_nhds h] with y hy using indicator_of_mem hy _
  have hm (x : M) (h : (t,x) ∉ Ω) : (fun x => Ω.indicator f (t,x)) =ᶠ[𝓝 x] fun _ => 0 := by
    have hx : x ∉ K := fun ⟨y,_,he⟩ => h (he ▸ y.property)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hz y hy
  refine ⟨fun x => ?_,HasCompactSupport.intro hK hz,fun x h v => ?_,fun x h => ?_⟩
  · by_cases h : (t,x) ∈ Ω
    · exact ((hf.slice_smooth hΩ h)).congr_of_eventuallyEq (hn x h)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hm x h)
  · rw [← hf.slice_derivative hΩ h le_rfl v,mvfderiv,mvfderiv,(hn x h).mfderiv_eq]
    rfl
  · rw [mvfderiv,(hm x h).mfderiv_eq,mfderiv_const]
    rfl

variable [T2Space M] (hθ : θ ∈ O) (hθ' : θ' ∈ O) (l' : ℝ)
    (hΩ : RelOpen J Ω) (hs : Ω ⊆ domain P θ θ') {H : ℝ × M → ℂ} (hH : RegularOn E J 1 H Ω)
    (ht : t ∈ J.carrier) (hc : HasCompactSupport fun x : {x : M // (t,x) ∈ Ω} => H (t,x))

variable (θ θ' H t) in
/-- The zero extension of `(b/h)H` to a slice. -/
def weighted (Ω : Set (ℝ × M)) (x : M) : ℂ :=
  Ω.indicator (fun q => phaseWeight P θ θ' q • H q) (t,x)

section Pointwise

include hθ hθ' hΩ hs hH ht hc

private theorem weighted_spec : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) 1 (weighted P θ θ' t H Ω) ∧
      HasCompactSupport (weighted P θ θ' t H Ω) ∧
      (∀ x, (t,x) ∈ Ω → ∀ v : E, mvfderiv 𝓘(ℝ,E) (weighted P θ θ' t H Ω) x v =
        diff J (fun q => phaseWeight P θ θ' q • H q) (t,x) ((0:ℝ),v)) ∧
      ∀ x, (t,x) ∉ Ω → mvfderiv 𝓘(ℝ,E) (weighted P θ θ' t H Ω) x = 0 := by
  have hr : RegularOn E J 1 (fun q => phaseWeight P θ θ' q • H q) Ω :=
    (regular_weight (m := 1) P hθ hθ' hs).smul hH
  have h₀ : HasCompactSupport ((fun x : {x : M // (t,x) ∈ Ω} => phaseWeight P θ θ' (t,x)) •
      fun x : {x : M // (t,x) ∈ Ω} => H (t,x)) := HasCompactSupport.smul_left hc
  exact zero_extension (f := fun q => phaseWeight P θ θ' q • H q) hΩ ht hr h₀

omit [T2Space M] hΩ hH hc in
private theorem left_row (x : M) : weighted P θ θ' t H Ω x *
    mvfderiv 𝓘(ℝ,E) (fun x => phaseFactor P θ θ' l l' (t,x)) x (onSlice (fun q => U P q θ θ') t x) =
      -(Complex.I * l) * (phaseFactor P θ θ' l l' (t,x) * Ω.indicator H (t,x)) := by
  have h₁ : mvfderiv 𝓘(ℝ,E) (fun x => phaseFactor P θ θ' l l' (t,x)) x
      (onSlice (fun q => U P q θ θ') t x) =
      -(Complex.I * (l * (P.b (t,x) θ)⁻¹ * sinSq P (t,x) θ θ' : ℝ)) *
        phaseFactor P θ θ' l l' (t,x) :=
    ((regular_of_smooth (smooth_factor P hθ hθ' l l') 1 (space J M)).slice_derivative
      relOpen_space (p := (t,x)) ⟨ht,mem_univ _⟩ le_rfl _).trans
        (factor_U P hθ hθ' l l' (p := (t,x)) ht)
  rw [h₁,weighted]
  by_cases h : (t,x) ∈ Ω
  · rw [indicator_of_mem h,indicator_of_mem h,phaseWeight,Complex.real_smul]
    have hb : (P.b (t,x) θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.b_pos (p := (t,x)) ht hθ).ne'
    have hh : (sinSq P (t,x) θ θ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs h).2.ne'
    push_cast
    field_simp
  · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul,mul_zero,mul_zero]

omit hΩ hθ hθ' hs hH hc [T2Space M] in
private theorem log_row (x : M) (v : E) :
    mvfderiv 𝓘(ℝ,E) (Real.log ∘ fun x => D.n (t,x)) x v =
      diff J (fun q => Real.log (D.n q)) (t,x) ((0:ℝ),v) := by
  have hl : SmoothFunction J E fun q : ℝ × M => Real.log (D.n q) := fun χ hχ =>
    (D.smooth_lapse χ hχ).log fun _ hz => (D.lapseIn_pos ⟨hz.1.1,hz.2.2⟩).ne'
  exact (diff_slice (p := (t,x)) hl ht D v).symm

private theorem right_row (hl : l ≠ 0) (x : M) : phaseFactor P θ θ' l l' (t,x) *
    (mvfderiv 𝓘(ℝ,E) (weighted P θ θ' t H Ω) x (onSlice (fun q => U P q θ θ') t x) +
      (sliceDiv D (fun q => U P q θ θ') (t,x) +
        mvfderiv 𝓘(ℝ,E) (Real.log ∘ fun x => D.n (t,x)) x (onSlice (fun q => U P q θ θ') t x)) •
          weighted P θ θ' t H Ω x) =
      (Complex.I * l) * (phaseFactor P θ θ' l l' (t,x) *
        Ω.indicator (phaseOperator P θ θ' l H) (t,x)) := by
  obtain ⟨-,-,f₃,f₄⟩ := weighted_spec P hθ hθ' hΩ hs hH ht hc
  by_cases h : (t,x) ∈ Ω
  · have h₀ : weighted P θ θ' t H Ω x = phaseWeight P θ θ' (t,x) • H (t,x) := indicator_of_mem h _
    have h₁ := div4_log (D := D) (X := fun q => U P q θ θ') (p := (t,x)) ht
    rw [f₃ x h,log_row ht,h₀,indicator_of_mem h,phaseOperator_eq P hθ hθ' hΩ hs hH le_rfl h,h₁]
    have hc₀ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
    have hu : onSlice (fun q => U P q θ θ') t x = U P (t,x) θ θ' := rfl
    rw [hu,Complex.real_smul,Complex.real_smul]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  · have h₀ : weighted P θ θ' t H Ω x = 0 := indicator_of_notMem h _
    have h₁ : mvfderiv 𝓘(ℝ,E) (weighted P θ θ' t H Ω) x (onSlice (fun q => U P q θ θ') t x) = 0 :=
      congrArg (fun L => L (onSlice (fun q => U P q θ θ') t x)) (f₄ x h)
    rw [h₁,h₀,indicator_of_notMem h,smul_zero,add_zero,mul_zero,mul_zero]

end Pointwise

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E]
include hθ hθ' hΩ hs hH ht hc

private theorem parts : Coarea.Parts.Both (sliceVolume D t) (fun x => D.n (t,x)) (fun x =>
      weighted P θ θ' t H Ω x * mvfderiv 𝓘(ℝ,E) (fun x => phaseFactor P θ θ' l l' (t,x)) x
        (onSlice (fun q => U P q θ θ') t x)) ∧
    Coarea.Parts.Both (sliceVolume D t) (fun x => D.n (t,x)) (fun x =>
      phaseFactor P θ θ' l l' (t,x) *
        (mvfderiv 𝓘(ℝ,E) (weighted P θ θ' t H Ω) x (onSlice (fun q => U P q θ θ') t x) +
          (sliceDiv D (fun q => U P q θ θ') (t,x) + mvfderiv 𝓘(ℝ,E) (Real.log ∘ fun x => D.n (t,x))
            x (onSlice (fun q => U P q θ θ') t x)) • weighted P θ θ' t H Ω x)) ∧
    ∫ x, D.n (t,x) • (weighted P θ θ' t H Ω x *
      mvfderiv 𝓘(ℝ,E) (fun x => phaseFactor P θ θ' l l' (t,x)) x
        (onSlice (fun q => U P q θ θ') t x)) ∂sliceVolume D t =
      -∫ x, D.n (t,x) • (phaseFactor P θ θ' l l' (t,x) *
        (mvfderiv 𝓘(ℝ,E) (weighted P θ θ' t H Ω) x (onSlice (fun q => U P q θ θ') t x) +
          (sliceDiv D (fun q => U P q θ θ') (t,x) + mvfderiv 𝓘(ℝ,E) (Real.log ∘ fun x => D.n (t,x))
            x (onSlice (fun q => U P q θ θ') t x)) • weighted P θ θ' t H Ω x))
              ∂sliceVolume D t := by
  obtain ⟨f₁,f₂,-,-⟩ := weighted_spec P hθ hθ' hΩ hs hH ht hc
  have hX : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent 1 (T% (onSlice (fun q => U P q θ θ') t)) :=
    (slice_section (smooth_U P hθ hθ') ht).of_le (by exact_mod_cast le_top)
  have hn : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 fun x => D.n (t,x) :=
    (D.smooth_n.in_space ht).of_le (by exact_mod_cast le_top)
  have he : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) 1 fun x => phaseFactor P θ θ' l l' (t,x) := fun x =>
    (regular_of_smooth (smooth_factor P hθ hθ' l l') 1 (space J M)).slice_smooth
      relOpen_space (p := (t,x)) ⟨ht,mem_univ _⟩
  have hk : IsCompact (tsupport (weighted P θ θ' t H Ω) ∩
      tsupport fun x => phaseFactor P θ θ' l l' (t,x)) :=
    f₂.isCompact.inter_right (isClosed_tsupport _)
  have hpos (x : M) : 0 < D.n (t,x) := D.positive t ht x
  have hd (x : M) : sliceDiv D (fun q => U P q θ θ') (t,x) =
      (D.riemannian t ht).toSmoothMetric.divergence (onSlice (fun q => U P q θ θ') t) x :=
    sliceDiv_eq (D := D) (p := (t,x)) ht
  have h₁ := Coarea.Parts.integrable (stdOrthonormalBasis ℝ E)
    (D.riemannian t ht).toSmoothMetric hX hn hpos f₁ he hk
  have h₂ := Coarea.Parts.identity (stdOrthonormalBasis ℝ E)
    (D.riemannian t ht).toSmoothMetric hX hn hpos f₁ he hk
  simp only [hd,sliceVolume_eq D (stdOrthonormalBasis ℝ E) ht]
  exact ⟨h₁.left,h₁.right,h₂⟩

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] hθ hθ' hΩ hs hH ht hc in
private theorem both_scale {μ : Measure M} {w : M → ℝ} {F' : M → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : Coarea.Parts.Both μ w fun x => c * F' x) : Coarea.Parts.Both μ w F' := by
  have h₀ (z : ℂ) : c⁻¹ * (c * z) = z := inv_mul_cancel_left₀ hc z
  refine ⟨(h.base.const_mul c⁻¹).congr (.of_forall fun x => h₀ _),
    (h.weighted.const_mul c⁻¹).congr (.of_forall fun x => h₀ _),
    (h.product.const_mul c⁻¹).congr (.of_forall fun x => ?_)⟩
  change c⁻¹ * w x • (c * F' x) = w x • F' x
  rw [mul_smul_comm,h₀]

/-- **Lemma** `st:PIV-B2:adjoint` on a slice. If the restriction of `H` to `Ω ∩ Σ_t` has compact
support there, the zero extensions of `H` and of `𝓑_U H` satisfy
`∫ e^{iΦ} H n dμ_Σ = ∫ e^{iΦ} 𝓑_U H n dμ_Σ`. Both integrals converge absolutely, for `dμ_Σ` and for
`n dμ_Σ`. -/
theorem slice_adjoint (hl : l ≠ 0) :
    Coarea.Parts.Both (sliceVolume D t) (fun x => D.n (t,x))
      (fun x => phaseFactor P θ θ' l l' (t,x) * Ω.indicator H (t,x)) ∧
    Coarea.Parts.Both (sliceVolume D t) (fun x => D.n (t,x))
      (fun x => phaseFactor P θ θ' l l' (t,x) * Ω.indicator (phaseOperator P θ θ' l H) (t,x)) ∧
    ∫ x, D.n (t,x) • (phaseFactor P θ θ' l l' (t,x) * Ω.indicator H (t,x)) ∂sliceVolume D t =
      ∫ x, D.n (t,x) • (phaseFactor P θ θ' l l' (t,x) *
        Ω.indicator (phaseOperator P θ θ' l H) (t,x)) ∂sliceVolume D t := by
  obtain ⟨h₁,h₂,h₃⟩ := parts P hθ hθ' (l := l) l' hΩ hs hH ht hc
  simp only [left_row P hθ hθ' l' hs ht,right_row P hθ hθ' l' hΩ hs hH ht hc hl] at h₁ h₂ h₃
  have hc₀ : Complex.I * (l : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl)
  refine ⟨both_scale (neg_ne_zero.mpr hc₀) h₁,both_scale hc₀ h₂,?_⟩
  have h₄ (c : ℂ) (F' : M → ℂ) : ∫ x, D.n (t,x) • (c * F' x) ∂sliceVolume D t =
      c * ∫ x, D.n (t,x) • F' x ∂sliceVolume D t := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => (mul_smul_comm _ _ _).symm)
  rw [h₄,h₄,neg_mul,neg_inj] at h₃
  exact mul_left_cancel₀ hc₀ h₃

end Slices

section Slab

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] (D : NormalSlab J E M)

/-- Fubini's formula for the spacetime volume `dμ₄ = n dt dμ_Σ`. -/
theorem integral_slabVolume {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × M → F}
    (hf : Integrable f (slabVolume D)) :
    ∫ p, f p ∂slabVolume D =
      ∫ t in J.carrier, ∫ x, D.n (t,x) • f (t,x) ∂sliceVolume D t := by
  have hm := lapse_aemeasurable D
  have ht : ∀ᵐ p ∂flatVolume D, ENNReal.ofReal (D.n p) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul₀' hm ht).mp hf
  rw [slabVolume,integral_withDensity_eq_integral_toReal_smul₀ hm ht]
  refine (Measure.integral_compProd hi).trans (setIntegral_congr_fun (carrier_measurable J)
    fun t ht => integral_congr_ae (.of_forall fun x => ?_))
  exact congrArg (· • f (t,x)) (ENNReal.toReal_ofReal (D.positive t ht x).le)

/-- A continuous function on the slab is measurable for the spacetime volume. -/
theorem slab_measurable {F : Type*} [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F]
    [SecondCountableTopologyEither (ℝ × M) F] {f : ℝ × M → F} (hf : ContinuousOn f (space J M)) :
    AEStronglyMeasurable f (slabVolume D) := by
  have h := hf.aestronglyMeasurable (μ := flatVolume D) space_measurable
  rw [flatVolume_restrict D] at h
  exact h.mono_ac (withDensity_absolutelyContinuous _ _)

end Slab

section Global

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [T2Space M] [MeasurableSpace E] [BorelSpace E]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {θ θ' : A} {l : ℝ}
    {Ω : Set (ℝ × M)} (hθ : θ ∈ O) (hθ' : θ' ∈ O) (l' : ℝ)
include hθ hθ'

omit [T2Space M] in
/-- The phase has modulus one, so it preserves integrability. -/
theorem phased_integrable {F : ℝ × M → ℂ} (hF : Integrable F (slabVolume D)) :
    Integrable (fun p => phaseFactor P θ θ' l l' p * F p) (slabVolume D) :=
  hF.bdd_mul (slab_measurable D (smooth_continuousOn (smooth_factor P hθ hθ' l l')))
    (.of_forall fun p => (phaseFactor_norm P θ θ' l l' p).le)

/-- **Lemma** `st:PIV-B2:adjoint` on the slab. If the slices of `H` have compact support in
`Ω ∩ Σ_t` and both zero extensions belong to `L¹(dμ₄)`, then
`∫ e^{iΦ} H dμ₄ = ∫ e^{iΦ} 𝓑_U H dμ₄`. -/
theorem slab_adjoint (hl : l ≠ 0) (hΩ : RelOpen J Ω) (hs : Ω ⊆ domain P θ θ') {H : ℝ × M → ℂ}
    (hH : RegularOn E J 1 H Ω)
    (hc : ∀ t ∈ J.carrier, HasCompactSupport fun x : {x : M // (t,x) ∈ Ω} => H (t,x))
    (h₁ : Integrable (Ω.indicator H) (slabVolume D))
    (h₂ : Integrable (Ω.indicator (phaseOperator P θ θ' l H)) (slabVolume D)) :
    ∫ p, phaseFactor P θ θ' l l' p * Ω.indicator H p ∂slabVolume D =
      ∫ p, phaseFactor P θ θ' l l' p * Ω.indicator (phaseOperator P θ θ' l H) p ∂slabVolume D := by
  rw [integral_slabVolume D (phased_integrable P hθ hθ' l' h₁),
    integral_slabVolume D (phased_integrable P hθ hθ' l' h₂)]
  exact setIntegral_congr_fun (carrier_measurable J) fun t ht =>
    (slice_adjoint P hθ hθ' l' hΩ hs hH ht (hc t ht) hl).2.2

end Global

end Curvature.Optical.Canonical
