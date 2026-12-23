import Curvature.Aggregation.CompactSpatial.Currents
import Curvature.Optical.HessianProjection.PhaseAdjoint

/-!
# The weighted spatial adjoint for the sum of two normals

For Lemma `st:fd140-2:compact-adjoint`. Since `∇u = -aN`, the field `W = N+N'` satisfies
`W(Φ) = -(1+s)(λa-λ'a')`. By `h = -(1+s)q` the function `i(λa-λ'a')e^{iΦ}/q` is `W(e^{iΦ})/h`. For a
smooth scalar `R` with compact support on the slice `Σ_t`, and `h > 0` there, integration by parts
gives `∫ (R/h)W(e^{iΦ})w dμ_t = -∫ e^{iΦ}(div(RW/h)+(R/h)W(log w))w dμ_t` for every positive weight
`w`. The weight `w = n` gives `Div₄(RW/h)`, also after integration in `t`, and `w = 1` gives
`div_{g_t}(RW/h)`.
-/

open Filter Set Module Manifold IsManifold Function MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CompactSpatial

open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical Optical.PhaseSlab
open ClosedData (coords)
open Slab (side coord)

/-! ### The phase -/

section Phase

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {θ θ' : A} {p : ℝ × M}

/-- The coefficient `i(λa-λ'a')R/q` of the sum of the two orders. -/
def sumCoefficient (R : ℝ × M → ℝ) (θ θ' : A) (l l' : ℝ) (p : ℝ × M) : ℂ :=
  Complex.I * (((l * a P p θ - l' * a P p θ') / q P p θ θ' * R p : ℝ) : ℂ)

variable (hθ : θ ∈ O) (hθ' : θ' ∈ O) (l l' : ℝ)
include hθ hθ'

theorem smooth_sum : SmoothVector J fun q => ((0:ℝ),sumN P q θ θ') := fun χ hχ => by
  refine ((smooth_normal P hθ χ hχ).add (smooth_normal P hθ' χ hχ)).congr fun z _ => ?_
  have h : ((0:ℝ),sumN P (z.1,χ.symm z.2) θ θ') = ((0:ℝ),PhaseSlab.normal P (z.1,χ.symm z.2) θ) +
      ((0:ℝ),PhaseSlab.normal P (z.1,χ.symm z.2) θ') := Prod.ext (add_zero _).symm rfl
  exact (congrArg _ h).trans (map_add _ _ _)

variable (hp : p.1 ∈ J.carrier)
include hp

/-- `W(Φ) = -(1+s)(λa-λ'a')`. -/
theorem phase_sum : diff J (fun q => Φ P q θ θ' l l') p ((0:ℝ),sumN P p θ θ') =
    -((1 + s P p θ θ') * (l * a P p θ - l' * a P p θ')) := by
  have hs : p ∈ space J M := ⟨hp,mem_univ _⟩
  have h₁ := (regular_of_smooth (smooth_phase P hθ) 1 (space J M)).hasDiff relOpen_space hs le_rfl
  have h₂ := (regular_of_smooth (smooth_phase P hθ') 1 (space J M)).hasDiff relOpen_space hs le_rfl
  have h₃ : diff J (fun q => Φ P q θ θ' l l') p =
      l • diff J (P.phase θ) p - l' • diff J (P.phase θ') p :=
    diff_of_has hp ((h₁.const_mul l).sub (h₂.const_mul l'))
  have h₄ (ν : A) (hν : ν ∈ O) : diff J (P.phase ν) p ((0:ℝ),sumN P p θ θ') =
      -((P.b p ν)⁻¹ * D.slice p (PhaseSlab.normal P p ν) (sumN P p θ θ')) :=
    (diff_slice (smooth_phase P hν) hp D _).trans (covector P hp hν _).1
  have n₁ := PhaseSlab.normal_unit P hp hθ
  have n₂ := PhaseSlab.normal_unit P hp hθ'
  have n₃ := s_symm P (θ := θ) (θ' := θ') hp
  have n₄ : D.slice p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ') = s P p θ θ' := rfl
  rw [h₃,sub_apply,smul_apply,smul_apply,h₄ θ hθ,h₄ θ' hθ',sumN,map_add,map_add,n₁,n₂,n₃,n₄,a,a]
  simp only [smul_eq_mul]
  ring

/-- `W(e^{iΦ}) = -i(1+s)(λa-λ'a')e^{iΦ}`. -/
theorem factor_sum : diff J (phaseFactor P θ θ' l l') p ((0:ℝ),sumN P p θ θ') =
    -(Complex.I * ((1 + s P p θ θ') * (l * a P p θ - l' * a P p θ') : ℝ)) *
      phaseFactor P θ θ' l l' p := by
  have hs : p ∈ space J M := ⟨hp,mem_univ _⟩
  have h₁ := (regular_of_smooth (smooth_Φ P hθ hθ' l l') 1 (space J M)).hasDiff
    relOpen_space hs le_rfl
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt _ h₁).const_mul Complex.I
  have h₃ := diff_of_has (f := phaseFactor P θ θ' l l') hp h₂.cexp
  have hx : p.2 ∈ (preferred (E := E) p).source := preferred_source p
  rw [h₃]
  change Complex.exp (Complex.I * ((coord (preferred (E := E) p) (fun q => Φ P q θ θ' l l')
    (coords (preferred p) p) : ℝ) : ℂ)) * (Complex.I *
      ((diff J (fun q => Φ P q θ θ' l l') p ((0:ℝ),sumN P p θ θ') : ℝ) : ℂ)) = _
  rw [coord_apply hx,phase_sum P hθ hθ' l l' hp,phaseFactor]
  push_cast
  ring

/-- `(R/h)W(e^{iΦ}) = e^{iΦ} i(λa-λ'a')R/q` where `h > 0`. -/
theorem factor_coefficient (h₀ : p ∈ domain P θ θ') (R : ℝ × M → ℝ) :
    ((R p / sinSq P p θ θ' : ℝ) : ℂ) *
        diff J (phaseFactor P θ θ' l l') p ((0:ℝ),sumN P p θ θ') =
      phaseFactor P θ θ' l l' p * sumCoefficient P R θ θ' l l' p := by
  have h₁ := (angle_scalars P hp hθ hθ').2.1
  have h₂ : sinSq P p θ θ' ≠ 0 := h₀.2.ne'
  have h₃ : q P p θ θ' ≠ 0 := fun h => h₂ (by rw [h₁,h,neg_zero,zero_mul])
  have h₄ : 1 + s P p θ θ' ≠ 0 := fun h => h₂ (by rw [h₁,h,mul_zero])
  have h₅ : R p / sinSq P p θ θ' * ((1 + s P p θ θ') * (l * a P p θ - l' * a P p θ')) =
      -((l * a P p θ - l' * a P p θ') / q P p θ θ' * R p) := by
    rw [h₁]
    field_simp
  rw [factor_sum P hθ hθ' l l' hp,sumCoefficient]
  have h₆ := congrArg (fun x : ℝ => (x : ℂ)) h₅
  simp only [Complex.ofReal_mul _ ((1 + s P p θ θ') * _),Complex.ofReal_neg] at h₆
  linear_combination (-Complex.I * phaseFactor P θ θ' l l' p) * h₆

end Phase

/-! ### Slices and the slab -/

section Slices

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {θ θ' : A} {t : ℝ}
    {R : ℝ × M → ℝ} (hθ : θ ∈ O) (hθ' : θ' ∈ O) (l l' : ℝ)

/-- The derivative of `log n` along a slice. -/
theorem log_slope (D : NormalSlab J E M) (ht : t ∈ J.carrier) (x : M) (v : E) :
    mvfderiv 𝓘(ℝ,E) (Real.log ∘ fun x => D.n (t,x)) x v =
      diff J (fun q => Real.log (D.n q)) (t,x) ((0:ℝ),v) := by
  have hl : SmoothFunction J E fun q : ℝ × M => Real.log (D.n q) := fun χ hχ =>
    (D.smooth_lapse χ hχ).log fun _ hz => (D.lapseIn_pos ⟨hz.1.1,hz.2.2⟩).ne'
  exact (diff_slice (p := (t,x)) hl ht D v).symm

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E]
    (ht : t ∈ J.carrier) (hd : ∀ x, (t,x) ∈ domain P θ θ') (hR : SmoothFunction J E R)
    (hc : HasCompactSupport fun x => R (t,x))
include hθ hθ' ht hd hR hc

/-- The spatial adjoint on a slice for the field `W` and a positive `C¹` weight `w`. -/
theorem weighted_adjoint {w : M → ℝ} (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 w) (hpos : ∀ x, 0 < w x) :
    ∫ x, w x • (phaseFactor P θ θ' l l' (t,x) * sumCoefficient P R θ θ' l l' (t,x))
        ∂sliceVolume D t =
      -∫ x, w x • (phaseFactor P θ θ' l l' (t,x) *
        ((sliceDiv D (fun q => (R q / sinSq P q θ θ') • sumN P q θ θ') (t,x) +
          R (t,x) / sinSq P (t,x) θ θ' *
            mvfderiv 𝓘(ℝ,E) (Real.log ∘ w) x (onSlice (fun q => sumN P q θ θ') t x) : ℝ) : ℂ))
              ∂sliceVolume D t := by
  have hΩ : RelOpen J (domain P θ θ') := domain_open P hθ hθ'
  have hr : RegularOn E J 1 (fun q => R q / sinSq P q θ θ') (domain P θ θ') :=
    ((regular_inverse (m := 1) P hθ hθ' (subset_refl _)).smul (regular_of_smooth hR 1 _)).congr
      fun q _ => by rw [smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hz := hr.comp_linear Complex.ofRealCLM
  have f₁ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) 1 fun x => ((R (t,x) / sinSq P (t,x) θ θ' : ℝ) : ℂ) :=
    fun x => hz.slice_smooth hΩ (hd x)
  have f₂ (x : M) (v : E) :
      mvfderiv 𝓘(ℝ,E) (fun x => ((R (t,x) / sinSq P (t,x) θ θ' : ℝ) : ℂ)) x v =
        ((mvfderiv 𝓘(ℝ,E) (fun x => R (t,x) / sinSq P (t,x) θ θ') x v : ℝ) : ℂ) := by
    have h₁ := hz.slice_derivative hΩ (hd x) le_rfl v
    have h₂ := hr.slice_derivative hΩ (hd x) le_rfl v
    refine h₁.trans ((congrArg (fun L => L ((0:ℝ),v))
      (hr.diff_linear hΩ (hd x) le_rfl Complex.ofRealCLM)).trans ?_)
    exact congrArg (fun r : ℝ => (r : ℂ)) h₂.symm
  have hX : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent 1 (T% (onSlice (fun q => sumN P q θ θ') t)) :=
    (slice_section (smooth_sum P hθ hθ') ht).of_le (by exact_mod_cast le_top)
  have he : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) 1 fun x => phaseFactor P θ θ' l l' (t,x) := fun x =>
    (regular_of_smooth (smooth_factor P hθ hθ' l l') 1 (space J M)).slice_smooth
      relOpen_space (p := (t,x)) ⟨ht,mem_univ _⟩
  have hk : IsCompact (tsupport (fun x => ((R (t,x) / sinSq P (t,x) θ θ' : ℝ) : ℂ)) ∩
      tsupport fun x => phaseFactor P θ θ' l l' (t,x)) := by
    refine IsCompact.inter_right (HasCompactSupport.mono hc fun x hx h => hx ?_)
      (isClosed_tsupport _)
    change R (t,x) = 0 at h
    change ((R (t,x) / sinSq P (t,x) θ θ' : ℝ) : ℂ) = 0
    rw [h,zero_div,Complex.ofReal_zero]
  have h₁ := Coarea.Parts.identity (stdOrthonormalBasis ℝ E)
    (D.riemannian t ht).toSmoothMetric hX hw hpos f₁ he hk
  rw [← sliceVolume_eq D (stdOrthonormalBasis ℝ E) ht] at h₁
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (h₁.trans (congrArg (-·)
    (integral_congr_ae (.of_forall fun x => ?_))))
  · refine congrArg (w x • ·) ((factor_coefficient P hθ hθ' l l' ht (hd x) R).symm.trans ?_)
    exact congrArg _ ((regular_of_smooth (smooth_factor P hθ hθ' l l') 1
      (space J M)).slice_derivative relOpen_space (p := (t,x)) ⟨ht,mem_univ _⟩ le_rfl _).symm
  · refine congrArg (w x • ·) (congrArg (phaseFactor P θ θ' l l' (t,x) * ·) ?_)
    have h₂ : sliceDiv D (fun q => (R q / sinSq P q θ θ') • sumN P q θ θ') (t,x) =
        R (t,x) / sinSq P (t,x) θ θ' * (D.riemannian t ht).toSmoothMetric.divergence
          (onSlice (fun q => sumN P q θ θ') t) x +
        mvfderiv 𝓘(ℝ,E) (fun x => R (t,x) / sinSq P (t,x) θ θ') x
          (onSlice (fun q => sumN P q θ θ') t x) := by
      rw [sliceDiv_eq (D := D) (p := (t,x)) ht]
      exact HessianProjection.divergence_smul (D.riemannian t ht).toSmoothMetric
        (V := onSlice (fun q => sumN P q θ θ') t)
        ((hr.slice_smooth hΩ (hd x)).mdifferentiableAt (by simp))
        ((slice_section (smooth_sum P hθ hθ') ht x).mdifferentiableAt (by simp))
    change _ + _ • (((R (t,x) / sinSq P (t,x) θ θ' : ℝ)) : ℂ) = _
    rw [f₂ x,h₂,Complex.real_smul]
    push_cast
    ring

/-- The adjoint on a slice for `dμ_t`, with the divergence `div_{g_t}(RW/h)`. -/
theorem slice_adjoint : ∫ x, phaseFactor P θ θ' l l' (t,x) * sumCoefficient P R θ θ' l l' (t,x)
      ∂sliceVolume D t =
    -∫ x, phaseFactor P θ θ' l l' (t,x) *
      ((sliceDiv D (fun q => (R q / sinSq P q θ θ') • sumN P q θ θ') (t,x) : ℝ) : ℂ)
        ∂sliceVolume D t := by
  have h := weighted_adjoint P hθ hθ' l l' ht hd hR hc (w := fun _ => 1) contMDiff_const
    fun _ => one_pos
  have h₁ (x : M) : mvfderiv 𝓘(ℝ,E) (Real.log ∘ fun _ : M => (1:ℝ)) x
      (onSlice (fun q => sumN P q θ θ') t x) = 0 := by
    have h₂ : (Real.log ∘ fun _ : M => (1:ℝ)) = fun _ => Real.log 1 := rfl
    rw [h₂,mvfderiv,mfderiv_const]
    rfl
  simpa only [h₁,mul_zero,add_zero,one_smul] using h

/-- The adjoint on a slice for `n dμ_t`, with the divergence `Div₄(RW/h)`. -/
theorem lapse_adjoint : ∫ x, D.n (t,x) • (phaseFactor P θ θ' l l' (t,x) *
      sumCoefficient P R θ θ' l l' (t,x)) ∂sliceVolume D t =
    -∫ x, D.n (t,x) • (phaseFactor P θ θ' l l' (t,x) *
      ((div4 D (fun q => (R q / sinSq P q θ θ') • sumN P q θ θ') (t,x) : ℝ) : ℂ))
        ∂sliceVolume D t := by
  have hn : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 fun x => D.n (t,x) :=
    (D.smooth_n.in_space ht).of_le (by exact_mod_cast le_top)
  refine (weighted_adjoint P hθ hθ' l l' ht hd hR hc hn (D.positive t ht)).trans (congrArg (-·)
    (integral_congr_ae (.of_forall fun x => ?_)))
  refine congrArg (D.n (t,x) • ·) (congrArg (fun r : ℝ => phaseFactor P θ θ' l l' (t,x) *
    (r : ℂ)) ?_)
  have h₂ : ((0:ℝ),(R (t,x) / sinSq P (t,x) θ θ') • sumN P (t,x) θ θ') =
      (R (t,x) / sinSq P (t,x) θ θ') • ((0:ℝ),sumN P (t,x) θ θ') :=
    Prod.ext (smul_zero _).symm rfl
  rw [div4_log (D := D) (p := (t,x)) ht,log_slope D ht,h₂,map_smul,smul_eq_mul]
  rfl

end Slices

section Slab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [MeasurableSpace E] [BorelSpace E]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {θ θ' : A}
    {R : ℝ × M → ℝ} (hθ : θ ∈ O) (hθ' : θ' ∈ O) (l l' : ℝ)
include hθ hθ'

/-- The adjoint on the slab for `dV = n dt dμ_t`, with the divergence `Div₄(RW/h)`. The integration
by parts is only in the slices. -/
theorem slab_adjoint (hd : space J M ⊆ domain P θ θ') (hR : SmoothFunction J E R)
    (hc : ∀ t ∈ J.carrier, HasCompactSupport fun x => R (t,x))
    (h₁ : Integrable (fun p => phaseFactor P θ θ' l l' p * sumCoefficient P R θ θ' l l' p)
      (slabVolume D))
    (h₂ : Integrable (fun p => phaseFactor P θ θ' l l' p *
      ((div4 D (fun q => (R q / sinSq P q θ θ') • sumN P q θ θ') p : ℝ) : ℂ)) (slabVolume D)) :
    ∫ p, phaseFactor P θ θ' l l' p * sumCoefficient P R θ θ' l l' p ∂slabVolume D =
      -∫ p, phaseFactor P θ θ' l l' p *
        ((div4 D (fun q => (R q / sinSq P q θ θ') • sumN P q θ θ') p : ℝ) : ℂ)
          ∂slabVolume D := by
  rw [integral_slabVolume D h₁,integral_slabVolume D h₂,← integral_neg]
  exact setIntegral_congr_fun (carrier_measurable J) fun t ht =>
    lapse_adjoint P hθ hθ' l l' ht (fun x => hd ⟨ht,mem_univ _⟩) hR (hc t ht)

end Slab

end Curvature.Aggregation.CompactSpatial
