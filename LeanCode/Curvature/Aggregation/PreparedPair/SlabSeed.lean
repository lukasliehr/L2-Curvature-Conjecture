import Curvature.Aggregation.OrientedGram.ProductIdentity
import Curvature.Optical.HessianProjection.Second.Angles

/-!
# The second adjoint of the normal seed in a smooth optical family

Lemma `st:a23-normal-seed:adjoint` on the slab `[0,S] × ℝ³` in the fields of a smooth family of
optical functions over the sphere, for two angles `ω, ω'` with `g(N,N') < 1` and two radii
`λ, λ' > 0`. The functions `f, f'` are smooth up to the two faces and `f` vanishes off
`[0,S] × K₀`. The form for two arbitrary optical functions is `PreparedPair.normal_seed`.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- `C_q = τ' + d - χ(V,V)/q + (ζ+k₁)(V) + qk(N,N)`. -/
def seedRate (p : ℝ × M) (θ θ' : A) : ℝ :=
  PhaseSlab.tau P p θ' + nonaffinity P p θ -
      chi P p θ (V P p θ θ') (V P p θ θ') / q P p θ θ' +
    (zeta P p θ (V P p θ θ') + k₁ P p θ (V P p θ θ')) +
      q P p θ θ' * D.k p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ)

/-- The derivative `Nf` along the normal of the angle `θ`. -/
def normalSlope (f : ℝ × M → ℝ) (θ : A) (p : ℝ × M) : ℝ :=
  diff J f p ((0:ℝ),PhaseSlab.normal P p θ)

/-- The numerator `(Lf+Vf+qNf)G + fL'G + C_q fG` with `G = N'f'`. -/
def seedBulk (f f' : ℝ × M → ℝ) (p : ℝ × M) (θ θ' : A) : ℝ :=
  (diff J f p (P.L p θ) + diff J f p ((0:ℝ),V P p θ θ') + q P p θ θ' * normalSlope P f θ p) *
      normalSlope P f' θ' p + f p * diff J (normalSlope P f' θ') p (P.L p θ') +
    seedRate P p θ θ' * f p * normalSlope P f' θ' p

end Curvature.Optical.Canonical

namespace Curvature.Aggregation.PreparedPair

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (slabVolume sliceVolume)
open OrientedGram
open Slab (side)

section Flux

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {z : Event → ℂ} {Y : Event → ℝ × Space} {K₀ : Set Space}

/-- The flux formula for a complex multiple `zY` of a real smooth field, with `z` supported in
`[0,S] × K₀`: `∫ (z div Y + Y(z)) dμ₄` is the difference of the integrals of `n dt(Y) z`. -/
theorem scaled_flux (hz : ContDiffOn ℝ ∞ z (side (Icc 0 S) Space))
    (hY : SmoothVector (Time.Domain.closedInterval hS) Y) (hK : IsCompact K₀)
    (h₀ : ∀ p ∈ side (Icc 0 S) Space, p.2 ∉ K₀ → z p = 0) :
    Integrable (fun p => z p * D.currentDivergence Y p +
      diff (Time.Domain.closedInterval hS) z p (Y p)) (slabVolume D) ∧
    (∀ t ∈ Icc 0 S, Integrable (fun x => ((D.n (t,x) * (Y (t,x)).1 : ℝ) : ℂ) * z (t,x))
      (sliceVolume D t)) ∧
    ∫ p, (z p * D.currentDivergence Y p +
        diff (Time.Domain.closedInterval hS) z p (Y p)) ∂slabVolume D =
      (∫ x, ((D.n (S,x) * (Y (S,x)).1 : ℝ) : ℂ) * z (S,x) ∂sliceVolume D S) -
        ∫ x, ((D.n (0,x) * (Y (0,x)).1 : ℝ) : ℂ) * z (0,x) ∂sliceVolume D 0 := by
  have hr : SmoothVector (Time.Domain.closedInterval hS) fun p => (z p).re • Y p :=
    Canonical.smooth_smul
      (Buffer.function_of_contDiff (Complex.reCLM.contDiff.comp_contDiffOn hz)) hY
  have hi : SmoothVector (Time.Domain.closedInterval hS) fun p => (z p).im • Y p :=
    Canonical.smooth_smul
      (Buffer.function_of_contDiff (Complex.imCLM.contDiff.comp_contDiffOn hz)) hY
  obtain ⟨a₁,a₂,a₃⟩ := product_flux (D := D) hr hK fun p hp hp' => by
    rw [h₀ p hp hp',Complex.zero_re,zero_smul]
  obtain ⟨b₁,b₂,b₃⟩ := product_flux (D := D) hi hK fun p hp hp' => by
    rw [h₀ p hp hp',Complex.zero_im,zero_smul]
  have hd : (fun p => Coarea.complexPart (D.currentDivergence (fun p => (z p).re • Y p) p)
      (D.currentDivergence (fun p => (z p).im • Y p) p)) =ᵐ[slabVolume D]
        fun p => z p * D.currentDivergence Y p +
          diff (Time.Domain.closedInterval hS) z p (Y p) := by
    filter_upwards [slabVolume_mem D] with p hp
    exact complexDivergence_smul hz hY ⟨hp,mem_univ _⟩
  have hc (t : ℝ) (x : Space) : Coarea.complexPart (D.n (t,x) * ((z (t,x)).re • Y (t,x)).1)
      (D.n (t,x) * ((z (t,x)).im • Y (t,x)).1) =
        ((D.n (t,x) * (Y (t,x)).1 : ℝ) : ℂ) * z (t,x) := by
    rw [Prod.smul_fst,Prod.smul_fst,smul_eq_mul,smul_eq_mul,mul_left_comm,
      mul_left_comm (D.n (t,x)) (z (t,x)).im,Coarea.complexPart_mul,mul_comm]
  have hs (t : ℝ) (ht : t ∈ Icc 0 S) := Coarea.complexPart_integrable (a₂ t ht) (b₂ t ht)
  have hv (t : ℝ) (ht : t ∈ Icc 0 S) := Coarea.complexPart_integral (a₂ t ht) (b₂ t ht)
  simp only [hc] at hs hv
  refine ⟨(Coarea.complexPart_integrable a₁ b₁).congr hd,hs,?_⟩
  rw [← integral_congr_ae hd,Coarea.complexPart_integral a₁ b₁,a₃,b₃,
    hv S (right_mem_Icc.mpr hS.le),hv 0 (left_mem_Icc.mpr hS.le),Coarea.complexPart_sub]

end Flux

section Seed

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) {θ θ' : Sphere}
    {l l' : ℝ} {f f' : Event → ℝ}

theorem normalSlope_smooth (hf' : ContDiffOn ℝ ∞ f' (side J.carrier Space)) (θ : Sphere) :
    ContDiffOn ℝ ∞ (Canonical.normalSlope P f' θ) (side J.carrier Space) :=
  (hf'.fderivWithin (NormalSlab.side_unique J Space) (by simp)).clm_apply
    (contDiffOn_const.prodMk (pair_fields_smooth P θ θ).1)

variable (hl : l ≠ 0) (hl' : l' ≠ 0) (hf : ContDiffOn ℝ ∞ f (side J.carrier Space))
    (hf' : ContDiffOn ℝ ∞ f' (side J.carrier Space))
include hl hl' hf hf'

/-- `Z = fG/(λλ'q)` is smooth on the closed slab. -/
theorem slabField_smooth (hq : ∀ p : Event, p.1 ∈ J.carrier → Canonical.q P p θ θ' ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => f p * Canonical.normalSlope P f' θ' p /
      (l * l' * Canonical.q P p θ θ')) (side J.carrier Space) :=
  (hf.mul (normalSlope_smooth P hf' θ')).div
    (contDiffOn_const.mul (pair_fields_smooth P θ θ').2.2.1) fun p hp =>
      mul_ne_zero (mul_ne_zero hl hl') (hq p hp.1)

/-- `L'Z + (div L')Z = [(Lf+Vf+qNf)G + fL'G + C_q fG]/(λλ'q)` on the closed slab. -/
theorem slab_transport {p : Event} (hp : p.1 ∈ J.carrier) (hq : Canonical.s P p θ θ' < 1) :
    diff J (fun p => f p * Canonical.normalSlope P f' θ' p / (l * l' * Canonical.q P p θ θ')) p
        (P.L p θ') + D.currentDivergence (fun p => P.L p θ') p *
          (f p * Canonical.normalSlope P f' θ' p / (l * l' * Canonical.q P p θ θ')) =
      Canonical.seedBulk P f f' p θ θ' / (l * l' * Canonical.q P p θ θ') := by
  have hs : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have h₀ : Canonical.q P p θ θ' ≠ 0 := (sub_neg.mpr hq).ne
  have hu := Buffer.side_unique J p hs
  have hG := normalSlope_smooth P hf' θ'
  have dQ := point_differentiable hs (pair_fields_smooth P θ θ').2.2.1
  have dR : DifferentiableWithinAt ℝ (fun p => l * l' * Canonical.q P p θ θ')
      (side J.carrier Space) p := dQ.const_mul (l * l')
  have hR : l * l' * Canonical.q P p θ θ' ≠ 0 := mul_ne_zero (mul_ne_zero hl hl') h₀
  have e₁ : diff J (fun p => l * l' * Canonical.q P p θ θ') p (P.L p θ') =
      l * l' * Canonical.transportQ P p θ θ' :=
    DFunLike.congr_fun ((dQ.hasFDerivWithinAt.const_mul (l * l')).fderivWithin hu) _
  have dI : DifferentiableWithinAt ℝ (fun p => (l * l' * Canonical.q P p θ θ')⁻¹)
      (side J.carrier Space) p := dR.inv hR
  have dF := point_differentiable hs hf
  have dG := point_differentiable hs hG
  have e₂ := deriv_product_real hs (dF.mul dG) dI (P.L p θ')
  have hN : PhaseSlab.normal P p θ ≠ PhaseSlab.normal P p θ' := fun hn => h₀ <| by
    rw [Canonical.q,Canonical.s,← hn,PhaseSlab.normal_unit P hp (mem_univ θ),sub_self]
  have e₃ := (Canonical.angles_quotient P hp (mem_univ θ) (mem_univ θ') hN).2
  have e₄ : diff J f p (P.L p θ') = diff J f p (P.L p θ) +
      diff J f p ((0:ℝ),Canonical.V P p θ θ') +
        Canonical.q P p θ θ' * Canonical.normalSlope P f θ p := by
    conv_lhs => rw [(null_exchange P p θ θ').2,map_add,map_add,map_smul,smul_eq_mul]
    rfl
  obtain ⟨e₅,e₆⟩ := null_divergence_value P θ' hp
  rw [div_eq_iff h₀] at e₃
  have hZ : diff J (fun p => f p * Canonical.normalSlope P f' θ' p /
      (l * l' * Canonical.q P p θ θ')) p (P.L p θ') =
      f p * Canonical.normalSlope P f' θ' p * -(((l * l' * Canonical.q P p θ θ') ^ 2)⁻¹ *
        (l * l' * Canonical.transportQ P p θ θ')) +
      (f p * diff J (Canonical.normalSlope P f' θ') p (P.L p θ') +
        diff J f p (P.L p θ') * Canonical.normalSlope P f' θ' p) *
          (l * l' * Canonical.q P p θ θ')⁻¹ := by
    rw [← e₁,← deriv_inverse hs dR hR,← deriv_product_real hs dF dG]
    exact e₂
  rw [hZ,e₅,e₆,e₃,e₄,Canonical.seedBulk,Canonical.seedRate,Canonical.nonaffinity,
    Canonical.nonaffinity]
  field_simp
  ring

end Seed

section Integral

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    (P : SpherePhase D) {θ θ' : Sphere} {l l' : ℝ} {f f' : Event → ℝ} {K₀ : Set Space}

/-- **Lemma `st:a23-normal-seed:adjoint`** for two angles of a smooth optical family. -/
theorem slab_seed (hs : ∀ p : Event, p.1 ∈ Icc 0 S → Canonical.s P p θ θ' < 1) (hl : 0 < l)
    (hl' : 0 < l') (hf : ContDiffOn ℝ ∞ f (side (Icc 0 S) Space))
    (hf' : ContDiffOn ℝ ∞ f' (side (Icc 0 S) Space)) (hK : IsCompact K₀)
    (h₀ : ∀ p ∈ side (Icc 0 S) Space, p.2 ∉ K₀ → f p = 0) :
    Integrable (fun p => Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
      (Complex.I * Canonical.a P p θ * f p * Canonical.normalSlope P f' θ' p / l'))
        (slabVolume D) ∧
    Integrable (fun p => Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
      ((Canonical.seedBulk P f f' p θ θ' / (l * l' * Canonical.q P p θ θ') : ℝ) : ℂ))
        (slabVolume D) ∧
    (∀ t ∈ Icc 0 S, Integrable (fun x =>
      Complex.exp (Complex.I * (Canonical.Φ P (t,x) θ θ' l l' : ℂ)) *
        ((f (t,x) * Canonical.normalSlope P f' θ' (t,x) /
          (l * l' * Canonical.q P (t,x) θ θ') : ℝ) : ℂ)) (sliceVolume D t)) ∧
    ∫ p, Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
        (Complex.I * Canonical.a P p θ * f p * Canonical.normalSlope P f' θ' p / l')
          ∂slabVolume D =
      (∫ p, Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
        ((Canonical.seedBulk P f f' p θ θ' / (l * l' * Canonical.q P p θ θ') : ℝ) : ℂ)
          ∂slabVolume D) -
      ((∫ x, Complex.exp (Complex.I * (Canonical.Φ P (S,x) θ θ' l l' : ℂ)) *
          ((f (S,x) * Canonical.normalSlope P f' θ' (S,x) /
            (l * l' * Canonical.q P (S,x) θ θ') : ℝ) : ℂ) ∂sliceVolume D S) -
        ∫ x, Complex.exp (Complex.I * (Canonical.Φ P (0,x) θ θ' l l' : ℂ)) *
          ((f (0,x) * Canonical.normalSlope P f' θ' (0,x) /
            (l * l' * Canonical.q P (0,x) θ θ') : ℝ) : ℂ) ∂sliceVolume D 0) := by
  have hq (p : Event) (hp : p.1 ∈ Icc 0 S) : Canonical.q P p θ θ' ≠ 0 :=
    (sub_neg.mpr (hs p hp)).ne
  have hZ := slabField_smooth P hl.ne' hl'.ne' hf hf' hq
  have hE : ContDiffOn ℝ ∞ (fun p => Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)))
      (side (Icc 0 S) Space) :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (phase_contDiff P θ θ' l l'))).cexp
  have hz : ContDiffOn ℝ ∞ (fun p => Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
      ((f p * Canonical.normalSlope P f' θ' p / (l * l' * Canonical.q P p θ θ') : ℝ) : ℂ))
        (side (Icc 0 S) Space) := hE.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hZ)
  obtain ⟨i₁,i₂,i₃⟩ := scaled_flux (D := D) hz (P.smooth_L (mem_univ θ')) hK fun p hp hp' => by
    rw [h₀ p hp hp',zero_mul,zero_div,Complex.ofReal_zero,mul_zero]
  have hA : ContDiffOn ℝ ∞ (fun p => Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
      (Complex.I * Canonical.a P p θ * f p * Canonical.normalSlope P f' θ' p / l'))
        (side (Icc 0 S) Space) := by
    have hr {φ : Event → ℝ} (hφ : ContDiffOn ℝ ∞ φ (side (Icc 0 S) Space)) :
        ContDiffOn ℝ ∞ (fun p => (φ p : ℂ)) (side (Icc 0 S) Space) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
    exact hE.mul ((((contDiffOn_const.mul (hr (pair_fields_smooth P θ θ').2.2.2)).mul
      (hr hf)).mul (hr (normalSlope_smooth P hf' θ'))).div_const _)
  have j₁ := (compact_integrable (D := D) hA.continuousOn hK fun p hp hp' => by
    simp only [h₀ p hp hp',Complex.ofReal_zero,mul_zero,zero_mul,zero_div]).1
  have he : (fun p => Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
      ((f p * Canonical.normalSlope P f' θ' p / (l * l' * Canonical.q P p θ θ') : ℝ) : ℂ) *
        D.currentDivergence (fun p => P.L p θ') p +
      diff (Time.Domain.closedInterval hS)
        (fun p => Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
        ((f p * Canonical.normalSlope P f' θ' p / (l * l' * Canonical.q P p θ θ') : ℝ) : ℂ)) p
          (P.L p θ')) =ᵐ[slabVolume D] fun p =>
      Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
        ((Canonical.seedBulk P f f' p θ θ' / (l * l' * Canonical.q P p θ θ') : ℝ) : ℂ) -
      Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) *
        (Complex.I * Canonical.a P p θ * f p * Canonical.normalSlope P f' θ' p / l') := by
    filter_upwards [slabVolume_mem D] with p hp
    have hp' : p ∈ side (Icc 0 S) Space := ⟨hp,mem_univ _⟩
    have dZ := point_differentiable hp' hZ
    rw [deriv_product hp' (point_differentiable hp' hE) (complex_differentiable dZ),
      factor_deriv hp' (point_differentiable hp' (phase_contDiff P θ θ' l l')),
      deriv_real hp' dZ,(phase_rays P hp).2,← slab_transport P hl.ne' hl'.ne' hf hf' hp (hs p hp)]
    have hl₀ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
    have hl₁ : (l' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl'.ne'
    have hq₀ : (Canonical.q P p θ θ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq p hp)
    generalize Complex.exp (Complex.I * (Canonical.Φ P p θ θ' l l' : ℂ)) = e
    generalize diff (Time.Domain.closedInterval hS) (fun p => f p *
      Canonical.normalSlope P f' θ' p / (l * l' * Canonical.q P p θ θ')) p (P.L p θ') = δ
    generalize D.currentDivergence (fun p => P.L p θ') p = κ
    push_cast
    field_simp
    ring
  have hn (t : ℝ) (ht : t ∈ Icc 0 S) (x : Space) :
      ((D.n (t,x) * (P.L (t,x) θ').1 : ℝ) : ℂ) = 1 := by
    have h₁ : (P.L (t,x) θ').1 = (D.n (t,x))⁻¹ := add_zero _
    rw [h₁,mul_inv_cancel₀ (D.positive t ht x).ne',Complex.ofReal_one]
  have i₁' := i₁.congr he
  have j₂ := (i₁'.add j₁).congr (.of_forall fun p => sub_add_cancel _ _)
  have h₁ : S ∈ Icc 0 S := right_mem_Icc.mpr hS.le
  have h₂ : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr hS.le
  refine ⟨j₁,j₂,fun t ht => (i₂ t ht).congr (.of_forall fun x => ?_),?_⟩
  · change ((D.n (t,x) * (P.L (t,x) θ').1 : ℝ) : ℂ) * _ = _
    rw [hn t ht x,one_mul]
  · have h₃ := (integral_congr_ae he).symm.trans i₃
    rw [integral_sub j₂ j₁] at h₃
    simp only [hn S h₁,hn 0 h₂,one_mul] at h₃
    exact eq_sub_of_add_eq (by rw [← h₃]; exact add_sub_cancel _ _)

end Integral

end Curvature.Aggregation.PreparedPair
