import Curvature.Initial.RowMultiplier.Kernel

/-!
# Arbitrary measurable restrictions of the divided input

The radial weight is taken in the original spectral variables.
Each restricted representative is an input of the same cap, with
no use of cancellation across disjoint spectral subsets.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowMultiplier
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open Inversion (Amplitude)
open DiagonalCaps (Side)
open RowRadial (ray pulse quotient profile b)
open Differentiate (unit normalization)
open Bounds (Bounded)
open CapFactor (restrict_input to_restriction)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable (P : Pair) (s t : Side P.caps) (f : s.inputs) (g : t.inputs)
    (w : Sphere) (rev : Bool) {v : Amplitude}

private theorem section_measurable {k : Space → Space → ℂ}
    (hk : Measurable (Function.uncurry k)) (x : Space) : Measurable (k x) := by
  have he : k x = Function.uncurry k ∘ (fun y => (x,y)) := rfl
  rw [he]
  exact hk.comp (measurable_const.prodMk measurable_id)

variable (v) in
theorem kernel_section (hv : Measurable v) (x : Space) :
    Measurable (kernel P s t f g w rev v x) :=
  section_measurable (k := kernel P s t f g w rev v) (kernel_measurable P s t f g w rev v hv) x

variable (v) in
theorem kernel_norm {C : ℝ} (hb : ∀ z, ‖v z‖ ≤ C) (x ξ : Space) :
    ‖kernel P s t f g w rev v x ξ‖ ≤ ‖ray t g P.G.u x w‖ * (‖quotient s f ξ‖ * C) := by
  rw [kernel,oriented_norm,norm_mul,pulse,norm_mul,CompactPair.wave_norm,mul_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb (x,unit ξ))
    (norm_nonneg (quotient s f ξ))) (norm_nonneg (ray t g P.G.u x w))

private theorem dominated {a C : ℝ} {k q : Space → ℂ}
    (hk : Measurable k) (hq : Integrable q volume)
    (hb : ∀ ξ, ‖k ξ‖ ≤ a * (‖q ξ‖ * C)) : Integrable k volume :=
  ((hq.norm.mul_const C).const_mul a).mono' hk.aestronglyMeasurable (.of_forall hb)

variable (v) in
theorem kernel_integrable (hv : Bounded v) (x : Space) :
    IntegrableOn (kernel P s t f g w rev v x) s.spectral := by
  obtain ⟨C,_,hb⟩ := hv.bound
  exact (dominated (a := ‖ray t g P.G.u x w‖) (C := C)
    (kernel_section P s t f g w rev v hv.measurable x) (RowRadial.quotient_integrable s f)
    (kernel_norm P s t f g w rev v hb x)).integrableOn

theorem divide {J : Set Space} (hJ : MeasurableSet J) (hS : J ⊆ s.spectral) :
    ∃ a : s.inputs, ⇑a.val =ᵐ[volume] J.indicator (quotient s f) ∧
      ‖a.val‖ₑ ≤ ENNReal.ofReal (P.caps.C₀ * P.caps.Λ⁻¹) * ‖f.val‖ₑ := by
  have hc := P.caps.C₀_pos
  have hl := P.caps.Λ_pos
  obtain ⟨a,ha,hn⟩ := restrict_input s f hJ hS (m := fun ξ => (‖ξ‖:ℂ)⁻¹)
    (Complex.measurable_ofReal.comp measurable_norm).inv
    (show 0 ≤ P.caps.C₀ * P.caps.Λ⁻¹ by positivity) (fun ξ hξ => by
      rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
      refine (inv_anti₀ (div_pos hl hc) (s.norm_bounds hξ).1).trans_eq ?_
      rw [inv_div,div_eq_mul_inv])
  have he : quotient s f = fun ξ => (‖ξ‖:ℂ)⁻¹ * s.rep f ξ := funext fun _ => div_eq_inv_mul ..
  exact ⟨a,by rw [he]; exact ha,hn⟩

theorem pulse_integral (hv : Bounded v) {a : s.inputs} {J : Set Space} (hJ : MeasurableSet J)
    (hS : J ⊆ s.spectral) (ha : ⇑a.val =ᵐ[volume] J.indicator (quotient s f)) (x : Space) :
    (∫ ξ in J, pulse s f P.G.u x ξ * v (x,unit ξ)) =
      normalization⁻¹ • (normalization • s.T P.G v a) x := by
  rw [to_restriction s P.G hv a hJ ha]
  dsimp only
  rw [integral_smul,inv_smul_smul₀ positive.ne']
  refine setIntegral_congr_fun hJ fun ξ hξ => ?_
  dsimp only [pulse,quotient,Differentiate.integrand,CompactPair.wave]
  rw [if_neg (s.ne_zero (hS hξ))]
  ring

def Transverse (P : Pair) (s t : Side P.caps) (v : Amplitude) (C D : ℝ) :=
  ∀ (a : s.inputs) (g : t.inputs) (w : Sphere), w ∈ t.cap →
    eLpNorm (fun x => ray t g P.G.u x w * (normalization • s.T P.G v a) x) 2 volume ≤
      ENNReal.ofReal (C * √(P.caps.Λ * P.caps.scale / P.d) * D) *
        ‖a.val‖ₑ * eLpNorm (profile t g w) 2 volume

def restrictionCost (C D : ℝ) :=
  normalization⁻¹ * (C * √(P.caps.Λ * P.caps.scale / P.d) * D) *
    (P.caps.C₀ * P.caps.Λ⁻¹) * ‖f.val‖ * (√(2*π) * b t g w)

variable {C D : ℝ}

theorem restriction_nonneg (hc : 0 ≤ C) (hd : 0 ≤ D) :
    0 ≤ restrictionCost P s t f g w C D := by
  have hn := positive
  have h₀ := P.caps.C₀_pos
  have hl := P.caps.Λ_pos
  have hb := RowRadial.b_nonneg t g w
  unfold restrictionCost
  positivity

theorem restricted (hv : Bounded v) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ht : Transverse P s t v C D) (hw : w ∈ t.cap)
    {J : Set Space} (hJ : MeasurableSet J) (hS : J ⊆ s.spectral) :
    eLpNorm (fun x => ∫ ξ in J, kernel P s t f g w rev v x ξ) 2 volume ≤
      ENNReal.ofReal (restrictionCost P s t f g w C D) := by
  obtain ⟨a,ha,hn⟩ := divide P s f hJ hS
  have he := ht a g w hw
  rw [RowRadial.profile_norm] at he
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (g := fun x => ray t g P.G.u x w * (normalization • s.T P.G v a) x)
    (c := normalization⁻¹) ?_ 2).trans ?_
  · filter_upwards with x
    rw [kernel_integral,pulse_integral P s f hv hJ hS ha,oriented_norm,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr positive.le),norm_mul,mul_left_comm]
  have hN := positive
  have h₀ := P.caps.C₀_pos
  have hl := P.caps.Λ_pos
  have hb := RowRadial.b_nonneg t g w
  refine (mul_le_mul_right (he.trans (mul_le_mul_left (mul_le_mul_right hn _) _)) _).trans_eq ?_
  unfold restrictionCost
  simp (disch := positivity) only [ENNReal.ofReal_mul,ofReal_norm,mul_assoc]

end Curvature.Initial.RowMultiplier
