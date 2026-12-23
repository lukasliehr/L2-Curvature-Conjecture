import Curvature.Aggregation.SpectralSum.Integrals
import Curvature.Optical.Lapse.FixedExterior.Values

/-!
# The operators `U`, `E` and `T` of the physical error

Definition `st:fd147-1:operators`. The outputs of smooth amplitudes are continuous with continuous
first spatial derivatives up to both caps, and the derivatives pass under the integral. With the
minus phase, `U_{m,r} = A_{a_m N^{⊗r}}`, `E_{m,r} = A_{(1-χ₀)cβ^m N^{⊗r}}` and
`T_{m,r} = A_{cβ^m N^{⊗r}} = U_{m,r} + E_{m,r}` for `r = 0, 1`. The tensors are covariant, with
the normal lowered by the metric. Their observer length is `|A_{a_m}h|` for `r = 0`, and for
`r = 1` it is the length of the complexified vector `A_{a_mN}h`, whose square is
`∑_k |A_{a_m g(N,E_k)}h|²`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere σ)
open AssembledError (covLength covLength_frame)
open Optical.Buffer (SliceFrame)
open Optical.Lapse.FixedExterior (evaluate operator power power_apply power_continuous)
open Optical.NormalData (minus)
open Spectral hiding annulus
open SpectralSum
open Strichartz (radialPower)

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {q : ℝ × Space → Sphere → V}
    {δ A : ℝ} {h : Space → ℂ} {x : ℝ × Space}

theorem synth_smul (z : ℂ) (q : ℝ × Space → Sphere → V) (h : Space → ℂ) (x : ℝ × Space) :
    X.synth (fun x θ => z • q x θ) h x = z • X.synth q h x := by
  refine Eq.trans (integral_congr_ae (.of_forall fun ξ => ?_)) (integral_smul z _)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,smul_zero]
  · simp only [integrand_apply _ _ _ hξ,smul_comm _ z]

/-! ### Outputs of smooth amplitudes -/

/-- The outputs are continuous with continuous first spatial derivatives through both caps, and the
derivatives pass under the integral, `∂_v(A_qh) = A_{∂_vq}h - iA_{b⁻¹g(N,v)q}(λh)`. -/
theorem synth_regular (hδ : 0 < δ) (hq : SmoothAmp S q) (d : Datum (band δ A) h) :
    SpaceC1 S (X.synth q h) ∧ ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ v : Space,
      spaceD (X.synth q h) x v = X.synth (fun x θ => spaceD (fun y => q y θ) x v) h x -
        Complex.I • X.synth (fun x θ =>
          (((X.b x θ)⁻¹ * X.datum.slab.slice x (X.N x θ) v : ℝ) : ℂ) • q x θ)
            (radialPower 1 h) x := by
  obtain ⟨h1,h2⟩ := synthesis_slab X.datum.pos X.phase_smooth hq (d.integrable (band_support hδ))
    ((radial_band d 1).1.integrable (band_support hδ))
  refine ⟨h1,fun x hx v => (h2 x hx v).trans ?_⟩
  have h3 : synthesis (fun θ => X.phase.u (x.1,x.2,θ)) (fun θ =>
      ((spaceD (fun y => X.phase.u (y.1,y.2,θ)) x v : ℝ) : ℂ) • q x θ) (radialPower 1 h) =
      (-1:ℂ) • X.synth (fun x θ => (((X.b x θ)⁻¹ * X.datum.slab.slice x (X.N x θ) v : ℝ) : ℂ) •
        q x θ) (radialPower 1 h) x := by
    rw [← X.synth_smul]
    refine X.synth_amplitude (q := fun x θ =>
      ((spaceD (fun y => X.phase.u (y.1,y.2,θ)) x v : ℝ) : ℂ) • q x θ) (fun θ => ?_) _
    rw [X.phase_slope hx θ v,Complex.ofReal_neg,neg_smul,neg_one_smul]
  rw [h3,smul_smul,mul_neg_one,neg_smul,← sub_eq_add_neg]
  rfl

/-! ### Complexified vectors -/

section Vector

variable {w : ℝ × Space → Sphere → CSpace} (hx : x.1 ∈ Icc 0 S) (hw : Continuous (w x))
    (hh : Integrable h)
include hx hw hh

/-- The Cartesian components of the output for a vector amplitude. -/
theorem synth_component (i : Fin 3) : X.synth w h x i = X.synth (fun x θ => w x θ i) h x :=
  X.synth_map hx (coordC i) hw hh

/-- The contraction of the output with a real vector. -/
theorem synth_lower (v : Space) : lowerC X.datum.slab x (X.synth w h x) v =
    X.synth (fun x θ => lowerC X.datum.slab x (w x θ) v) h x := by
  have hc (i : Fin 3) : Continuous fun θ => w x θ i :=
    (coordC i).continuous.comp hw
  let L : CSpace →L[ℂ] ℂ := ∑ i, (X.datum.slab.slice x (unitVec i) v : ℂ) •
    coordC i
  have hL (Y : CSpace) : L Y = lowerC X.datum.slab x Y v := by
    rw [lowerC_apply,sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h1 := X.synth_map hx L hw hh
  rw [hL] at h1
  exact h1.trans (X.synth_amplitude (fun θ => hL _) h)

/-- `|A_wh|² = ∑_k |A_{g(w,E_k)}h|²` in an adapted frame. -/
theorem synth_length (F : SliceFrame X.datum.slab) :
    vecLength X.datum.slab x (X.synth w h x) ^ 2 =
      ∑ k, ‖X.synth (fun x θ => lowerC X.datum.slab x (w x θ) (F.E k x)) h x‖ ^ 2 := by
  rw [vecLength_frame hx F]
  exact Finset.sum_congr rfl fun k _ => by rw [X.synth_lower hx hw hh]; rfl

end Vector

/-! ### The tensors `qN^{⊗r}` -/

/-- The amplitude `q N^{⊗r}` as a covariant tensor, with the normal lowered by the metric. -/
def tensorAmp (q : ℝ × Space → Sphere → ℂ) (r : ℕ) (x : ℝ × Space) (θ : Sphere) :
    (ℝ × Space) [×r]→L[ℝ] ℂ :=
  q x θ • power r (X.datum.slab.metric x ((0:ℝ),X.N x θ))

theorem tensorAmp_apply (q : ℝ × Space → Sphere → ℂ) {r : ℕ} (θ : Sphere)
    (Y : Fin r → ℝ × Space) : X.tensorAmp q r x θ Y =
      q x θ * ((∏ i, X.datum.slab.slice x (X.N x θ) (Y i).2 : ℝ) : ℂ) := by
  change q x θ * power r _ Y = _
  rw [power_apply]
  simp only [X.datum.slab.metric_apply,mul_zero,zero_mul,zero_add]
  rfl

section Tensor

variable {q : ℝ × Space → Sphere → ℂ} (hx : x.1 ∈ Icc 0 S) (hq : Continuous (q x))
include hx

theorem tensorAmp_continuous (hq : Continuous (q x)) (r : ℕ) : Continuous (X.tensorAmp q r x) := by
  have h1 : Continuous fun θ => X.datum.slab.metric x ((0:ℝ),X.N x θ) :=
    (X.datum.slab.metric x).continuous.comp (continuous_const.prodMk (X.normal_smooth.fibre hx))
  exact hq.smul ((power_continuous r).comp h1)

include hq
variable (hh : Integrable h)
include hh

/-- The values of the output on vectors, `r = 0, 1`. -/
theorem synth_tensor {r : ℕ} (Y : Fin r → ℝ × Space) : X.synth (X.tensorAmp q r) h x Y =
    X.synth (fun x θ => q x θ * ((∏ i, X.datum.slab.slice x (X.N x θ) (Y i).2 : ℝ) : ℂ)) h x :=
  (X.synth_map hx (evaluate Y) (X.tensorAmp_continuous hx hq r) hh).trans
    (X.synth_amplitude (fun θ => X.tensorAmp_apply q θ Y) h)

/-- The observer length for `r = 0`. -/
theorem size_tensor_zero :
    Optical.PhaseSlab.size X.datum.slab x (X.synth (X.tensorAmp q 0) h x) = ‖X.synth q h x‖ := by
  rw [Optical.Lapse.FixedExterior.size_scalar hx,X.synth_tensor hx hq hh]
  simp only [Finset.univ_eq_empty,Finset.prod_empty,Complex.ofReal_one,mul_one]

/-- The square of the observer length for `r = 1` in an adapted frame. -/
theorem size_tensor_one (F : SliceFrame X.datum.slab) :
    Optical.PhaseSlab.size X.datum.slab x (X.synth (X.tensorAmp q 1) h x) ^ 2 =
      ∑ k, ‖X.synth (fun x θ =>
        q x θ * (X.datum.slab.slice x (X.N x θ) (F.E k x) : ℂ)) h x‖ ^ 2 := by
  obtain ⟨e,he,ho⟩ := F.exists_basis_at hx
  let Z := X.synth (X.tensorAmp q 1) h x
  have h1 : Optical.PhaseSlab.size X.datum.slab x Z =
      covLength X.datum.slab x (continuousMultilinearCurryFin1 ℝ (ℝ × Space) ℂ Z) := by
    rw [covLength,LinearIsometryEquiv.symm_apply_apply]
  have h2 (Y : ℝ × Space) : continuousMultilinearCurryFin1 ℝ (ℝ × Space) ℂ Z Y =
      X.synth (fun x θ => q x θ * (X.datum.slab.slice x (X.N x θ) Y.2 : ℂ)) h x := by
    refine (X.synth_tensor hx hq hh (Fin.snoc 0 Y)).trans ?_
    simp [Fin.snoc]
  change Optical.PhaseSlab.size X.datum.slab x Z ^ 2 = _
  rw [h1,covLength_frame hx ho,h2]
  have h3 : X.synth (fun y θ => q y θ * (X.datum.slab.slice y (X.N y θ)
      (X.datum.slab.T x).2 : ℂ)) h x = 0 := X.synth_zero (fun θ => by
    change q x θ * (X.datum.slab.slice x (X.N x θ) 0 : ℂ) = 0
    rw [map_zero,Complex.ofReal_zero,mul_zero]) h
  rw [h3,norm_zero,zero_pow two_ne_zero,zero_add]
  exact Finset.sum_congr rfl fun k _ => by rw [h2,he]; rfl

/-- The observer length for `r = 1` is the length of the complexified vector `A_{qN}h`. -/
theorem size_tensor_vector : Optical.PhaseSlab.size X.datum.slab x (X.synth (X.tensorAmp q 1) h x) =
    vecLength X.datum.slab x (X.synth (fun x θ => scaled (q x θ) (X.N x θ)) h x) := by
  have hw : Continuous fun θ => scaled (q x θ) (X.N x θ) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => hq.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp (X.normal_smooth.fibre hx))))
  let F := AssembledError.sliceFrame X.datum.slab
  refine (sq_eq_sq₀ (Optical.PhaseSlab.size_nonneg _ _) (vecLength_nonneg _ _)).mp ?_
  rw [X.size_tensor_one hx hq hh F,
    X.synth_length (w := fun x θ => scaled (q x θ) (X.N x θ)) hx hw hh F]
  simp only [lowerC_scaled]

end Tensor

end SignedPrefix

end Curvature.Aggregation
