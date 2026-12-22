import Curvature.Initial.CapFactor.Restriction

/-!
# Cartesian kernels on all Borel spectral subsets
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

open Differentiate (integrand radial_mem radial_support)

def kernel (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (f : s.inputs)
    (x ξ : Space) := normalization • integrand P.G.u b.value (radial (s.rep f)) x ξ

theorem radial_measurable {B : Caps} (s : Side B) (f : s.inputs) :
    Measurable (radial (s.rep f)) :=
  (Complex.measurable_ofReal.comp measurable_norm).mul (s.rep_measurable f)

theorem kernel_measurable (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (f : s.inputs) :
    Measurable (Function.uncurry (kernel P s b f)) := by
  let L := fun z : Space × Space => (z.1,unit z.2)
  have hl : Measurable L := measurable_fst.prodMk (Differentiate.unit_measurable.comp measurable_snd)
  have hr : Measurable (fun z : Space × Space => (‖z.2‖ : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_snd.norm
  have hp := Complex.measurable_ofReal.comp (P.phase_smooth.continuous.measurable.comp hl)
  have hv := b.value_regular.continuous.measurable.comp hl
  have hm : Measurable (fun z : Space × Space => radial (s.rep f) z.2) :=
    (radial_measurable s f).comp measurable_snd
  have hi : Measurable (fun z : Space × Space => integrand P.G.u b.value (radial (s.rep f)) z.1 z.2) :=
    Measurable.ite ((measurableSet_singleton (0:Space)).preimage measurable_snd)
      (measurable_const (a := (0:ℂ)))
      (((((measurable_const (a := Complex.I)).mul hr).mul hp).cexp.mul hv).mul hm)
  exact (measurable_const (a := normalization)).fun_smul hi

theorem rep_mem {B : Caps} (s : Side B) (f : s.inputs) :
    MemLp (s.rep f) 2 volume := (Lp.memLp f.val).ae_eq (s.rep_ae f).symm

theorem rep_support {B : Caps} (s : Side B) (f : s.inputs) :
    ∀ᵐ ξ ∂volume, B.C₀ * B.Λ < ‖ξ‖ → s.rep f ξ = 0 :=
  .of_forall fun _ h => s.rep_off f (fun he => h.not_ge (s.norm_bounds he).2)

theorem kernel_integrable (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (f : s.inputs)
    (x : Space) : IntegrableOn (kernel P s b f x) s.spectral volume :=
  ((Differentiate.integrable P.phase_smooth.continuous.measurable b.value_regular.continuous
    (radial_mem (rep_mem s f) (rep_support s f)) (radial_support (rep_support s f)) x).smul
      normalization).integrableOn

variable (h : Data P s t b D E K Cco cT A) (f : s.inputs)
include h

theorem Data.bounded : Bounds.Bounded b.value :=
  ⟨b.value_regular.continuous.measurable,D,zero_le_one.trans h.size,
    h.value.value_le (zero_le_one.trans h.size)⟩

theorem Data.plain : s.CapBound P.G normalization (K*D) b.value := by
  have he : weighted P.G b 0 = b.value := funext fun _ => by simp [weighted]
  rw [← he]
  exact h.synthesis 0 (Nat.zero_le _)

theorem Data.low :
    eLpNorm (output P s b f) 2 volume ≤ ENNReal.ofReal (2*K*D) * ‖f.val‖ₑ := by
  refine (RowFields.to_volume P _ (.inl rfl)).trans
    ((mul_le_mul_right (h.synthesis 1 le_rfl f) 2).trans_eq ?_)
  rw [← mul_assoc, mul_assoc (2:ℝ),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]

theorem Data.restricted {J : Set Space} (hJ : MeasurableSet J) (hS : J ⊆ s.spectral) :
    eLpNorm (fun x => ∫ ξ in J, kernel P s b f x ξ) 2 volume ≤
      ENNReal.ofReal (2 * (K * D) * (P.caps.C₀ * P.caps.Λ) * ‖f.val‖) := by
  have hv := P.caps.C₀_pos
  have hl := P.caps.Λ_pos
  have hk := zero_lt_one.trans_le h.one
  have hd := zero_lt_one.trans_le h.size
  obtain ⟨g,hg,hn⟩ := restrict_input s f hJ hS (m := fun ξ => (‖ξ‖ : ℂ))
    (Complex.measurable_ofReal.comp measurable_norm) (mul_pos hv hl).le
    (fun ξ hξ => by rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]; exact (s.norm_bounds hξ).2)
  have he := to_restriction s P.G h.bounded g (h := radial (s.rep f)) hJ hg
  change normalization • s.T P.G b.value g = (fun x => ∫ ξ in J, kernel P s b f x ξ) at he
  rw [← he]
  refine (RowFields.to_volume P _ (.inl rfl)).trans
    ((mul_le_mul_right ((h.plain g).trans (mul_le_mul_right hn _)) 2).trans_eq ?_)
  simp (disch := positivity) only [ENNReal.ofReal_mul,ofReal_norm,ENNReal.ofReal_ofNat,mul_assoc]

end Curvature.Initial.CapFactor
