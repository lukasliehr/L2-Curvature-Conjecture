import Curvature.Optical.CapProducts.Fixed
import Curvature.Optical.CapProducts.Ray.Interval
import Curvature.Optical.CapProducts.Ray.Waves

/-!
# The full derivative along the centre rays

Step 1 of Theorem `st:a19-cap-products:ray`. The right side `V_J` of the phase transport splits into
the slot action of `𝖡_ν`, the integral with the own derivative LJ, the phase term with the factor
`|w|²` and the datum `(λ/Λ)h`, and the combined remainder. The last three have volume bounds, which
cost `(32/b₋)^{1/2}` in the source norm, and the first is a product with the area norm of `𝖡_ν`.
Hence `‖V_J‖_src ≤ Z_J + C E_J(1+k)D_k`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation (normalIncrement transportEnd)
open Aggregation.PhaseTransport (cx joint_increment joint_kernel kernel metricAdjoint prodCov_apply
  radialDatum rate remainder slotSum source wave)
open Aggregation.Spectral (angularMul)
open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab Buffer.FixedData
open PhaseSlab (cutWeight size size_add size_nonneg vsize)

section Symbols

variable {q : RayChoices} {S η : ℝ} {D : FixedData q.toFixedChoices S η} {F F' : Finset ℝ}
  {J : ℝ × Space → Sphere → ℝ} {e : ℝ}

/-- The symbols of the ray estimate are symbols of the fixed cap estimates. -/
theorem RaySymbol.fixed (h : RaySymbol D F J e) (hF : ∀ a ∈ F, a ∈ F') : Symbol D F' J e := by
  cases h with
  | one => exact .one
  | @weight a ha n =>
    have h1 : weightSymbol D a n = fun p θ => cutWeight D.toOpticalSlab q.ι a n p θ :=
      funext fun p => funext fun θ => cutSymbol_power D a n p θ
    rw [h1]
    exact .weight (hF a ha) n

/-- The product `b⁻¹J` is `b⁻¹` or the cut weight with the power `a - 1`. -/
theorem RaySymbol.lapse (h : RaySymbol D F J e) (hF : ∀ a ∈ F, a - 1 ∈ F') :
    ∃ G, Symbol D F' G e ∧ ∀ p ∈ region S, ∀ θ, J p θ * (D.b p θ)⁻¹ = G p θ := by
  cases h with
  | one => exact ⟨_,.lapse,fun p _ θ => one_mul _⟩
  | @weight a ha n =>
    refine ⟨_,.weight (hF a ha) n,fun p hp θ => ?_⟩
    have hb : D.b p θ ≠ 0 := (bMinus_pos.trans_le (D.b_bounds hp.1 p.2 θ).1).ne'
    rw [← cutSymbol_power D (a-1) n p θ,weightSymbol,Real.rpow_sub_one hb]
    ring

end Symbols

section Lengths

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {r : ℕ} {p : ℝ × Space}

theorem size_csmul (hp : p ∈ region S) (c : ℂ) (T : (ℝ × Space) [×r]→L[ℝ] ℂ) :
    size D.slab p (c • T) = ‖c‖ * size D.slab p T := by
  rw [← frameArray_norm D hp,← frameArray_norm D hp,map_smul,norm_smul]

variable {D} (E : CapDatum D)

/-- The length of a tensor integral is Borel on the slab. -/
theorem tensor_op_measurable {G : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℂ}
    (hG : D.Amplitude G) : Measurable ((region S).restrict fun p =>
      ENNReal.ofReal (size D.slab p (E.op _ G p))) := by
  haveI := tensor_finite r
  have hA := frameArray_amplitude D hG
  have h1 : (region S).restrict (fun p => ENNReal.ofReal (size D.slab p (E.op _ G p))) =
      fun p : ↥(region S) => ‖E.op _ (fun p θ => frameArray D p (G p θ)) p‖ₑ := funext fun p => by
    rw [(E.op_class hA p.2).2,← frameArray_op D hG E.class' p.2,frameArray_enorm D p.2,
      ← (E.op_class hG p.2).2]
    rfl
  rw [h1]
  exact (E.op_borel hA).enorm

theorem radial_datum : angularMul E.radial.χ E.radial.h =
    radialDatum (2^D.j) (angularMul E.χ E.h) := funext fun _ => mul_left_comm _ _ _

theorem cap_congr {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {G G' : ℝ × Space → Sphere → V} (h : ∀ θ, G p θ = G' p θ) : E.op V G p = E.op V G' p :=
  congrArg (fun g : Sphere → V => E.op V (fun _ => g) p) (funext h)

variable {J : ℝ × Space → Sphere → ℝ} (hJ : D.phase.JointFunction J)
include hJ

/-- The length of a cap integral of a smooth symbol is Borel on the slab. -/
theorem array_measurable (k : ℕ) : Measurable ((region S).restrict fun p =>
    ‖E.op _ (D.tensor k fun p θ => ((J p θ : ℝ) : ℂ)) p‖ₑ) := by
  have h := E.op_borel (smooth_amplitude hJ k)
  exact h.enorm

omit hJ in
variable (D) in
theorem square_joint : D.phase.JointFunction fun p θ =>
    D.slab.metric p (normalIncrement D.phase (2^D.j) θ D.ν p)
      (normalIncrement D.phase (2^D.j) θ D.ν p) := by
  have h1 : D.phase.JointFunction fun _ _ => (1:ℝ) := fun _ _ _ _ => contDiffOn_const
  have h2 := Dispersive.Rays.joint_eval (joint_kernel (r := 1) D.phase (2^D.j) D.ν h1)
    (fun _ => joint_increment (P := D.phase) (2^D.j) D.ν)
  have h3 (p : ℝ × Space) (θ : Sphere) :
      D.slab.metric p (normalIncrement D.phase (2^D.j) θ D.ν p)
        (normalIncrement D.phase (2^D.j) θ D.ν p) =
      kernel (r := 1) D.phase (2^D.j) D.ν (fun _ _ => 1) p θ
        fun _ => normalIncrement D.phase (2^D.j) θ D.ν p := by
    rw [kernel,_root_.smul_apply,prodCov_apply,Fin.prod_univ_one,one_smul]
    rfl
  simp only [h3]
  exact h2

omit hJ in
variable (D) in
theorem inverse_joint : D.phase.JointFunction fun p θ => (D.b p θ)⁻¹ := by
  have h := joint_power (D := D) (-1)
  simpa only [Real.rpow_neg_one] using h

theorem square_smooth : D.phase.JointFunction fun p θ => J p θ * (D.b p θ)⁻¹ *
    D.slab.metric p (normalIncrement D.phase (2^D.j) θ D.ν p)
      (normalIncrement D.phase (2^D.j) θ D.ν p) :=
  joint_mul (joint_mul hJ (inverse_joint D)) (square_joint D)

end Lengths

section Rate

variable {q : RayChoices} {S η : ℝ} (D : RayData q S η) (E : CapDatum D.toFixedData)
  {J : ℝ × Space → Sphere → ℝ} (hJ : D.phase.JointFunction J) (k : ℕ)
include hJ

/-- The pointwise bound of the right side `V_J`. -/
theorem rate_le {p : ℝ × Space} (hp : p ∈ region S) :
    size D.slab p (rate (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h) p) ≤
      endBound D.toBufferSlab D.ν p *
        (k * ‖E.op _ (D.tensor k fun p θ => ((J p θ : ℝ) : ℂ)) p‖) +
      (‖E.op _ (D.tensor k fun p θ => ((ownDeriv D.toFixedData J p θ : ℝ) : ℂ)) p‖ +
        (‖E.radial.op _ (D.tensor k fun p θ => ((squared D.toFixedData
            (fun p θ => J p θ * (D.b p θ)⁻¹) p θ : ℝ) : ℂ)) p‖ +
          size D.slab p (E.op _
            (fun p θ => cx (remainder (r := k) D.phase (2^D.j) D.ν J p θ)) p))) := by
  have hp1 : p.1 ∈ (Time.Domain.closedInterval D.pos).carrier := hp.1
  have hB := endBound_nonneg D.toBufferSlab D.ν (p := p)
  let G₂ (p : ℝ × Space) (θ : Sphere) : ℝ := J p θ * (D.b p θ)⁻¹ *
    D.slab.metric p (normalIncrement D.phase (2^D.j) θ D.ν p)
      (normalIncrement D.phase (2^D.j) θ D.ν p)
  let U := wave (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h) p
  let W₁ := wave (r := k) D.phase (2^D.j) D.ν (ownDeriv D.toFixedData J) (angularMul E.χ E.h) p
  let W₂ := wave (r := k) D.phase (2^D.j) D.ν G₂ (radialDatum (2^D.j) (angularMul E.χ E.h)) p
  let R := E.op _ (fun p θ => cx (remainder (r := k) D.phase (2^D.j) D.ν J p θ)) p
  have e0 : rate (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h) p =
      slotSum (metricAdjoint D.slab p (transportEnd D.phase D.ν p)) U +
        ((D.slab.n p : ℂ) • W₁ + (Complex.I * (D.slab.n p : ℂ) / 2) • W₂ + R) := by
    rw [show R = _ from op_field E _ p]
    rfl
  obtain ⟨hn,hn'⟩ := D.lapse p.1 hp.1 p.2
  have hn0 : 0 ≤ D.slab.n p := by linarith
  have hU : size D.slab p U = ‖E.op _ (D.tensor k fun p θ => ((J p θ : ℝ) : ℂ)) p‖ :=
    size_wave E hJ hp
  have h1 : size D.slab p (slotSum (metricAdjoint D.slab p (transportEnd D.phase D.ν p)) U) ≤
      endBound D.toBufferSlab D.ν p *
        (k * ‖E.op _ (D.tensor k fun p θ => ((J p θ : ℝ) : ℂ)) p‖) := by
    refine (size_slots D.slab hp1 U hB (vsize_adjoint D.slab hp1 hB
      (transportEnd_le D.toBufferSlab hp.1 D.ν))).trans_eq ?_
    rw [hU]
    ring
  have h2 : size D.slab p ((D.slab.n p : ℂ) • W₁) ≤
      ‖E.op _ (D.tensor k fun p θ => ((ownDeriv D.toFixedData J p θ : ℝ) : ℂ)) p‖ := by
    rw [size_csmul D.toFixedData hp,
      show size D.slab p W₁ = _ from size_wave E (ownDeriv_smooth hJ) hp,Complex.norm_real,
      Real.norm_of_nonneg hn0]
    exact mul_le_of_le_one_left (norm_nonneg _) hn'
  have h3 : size D.slab p ((Complex.I * (D.slab.n p : ℂ) / 2) • W₂) ≤
      ‖E.radial.op _ (D.tensor k fun p θ => ((squared D.toFixedData
        (fun p θ => J p θ * (D.b p θ)⁻¹) p θ : ℝ) : ℂ)) p‖ := by
    have a1 : W₂ = wave (r := k) D.phase (2^D.j) D.ν G₂ (angularMul E.radial.χ E.radial.h) p :=
      congrArg (fun h => wave (r := k) D.phase (2^D.j) D.ν G₂ h p) (radial_datum E).symm
    have a2 (θ : Sphere) : G₂ p θ = squared D.toFixedData
        (fun p θ => J p θ * (D.b p θ)⁻¹) p θ := by
      have a3 : D.slab.metric p (normalIncrement D.phase (2^D.j) θ D.ν p)
          (normalIncrement D.phase (2^D.j) θ D.ν p) = D.slab.length p (D.w p θ)^2 := by
        rw [D.length_sq hp.1,PhaseSlab.metric_slice]
        have a4 : (normalIncrement D.phase (2^D.j) θ D.ν p).1 = 0 := by
          change √(2^D.j) * ((0:ℝ) - 0) = 0
          rw [sub_zero,mul_zero]
        rw [a4,mul_zero,zero_add]
        rfl
      change J p θ * (D.b p θ)⁻¹ * _ = _ * (J p θ * (D.b p θ)⁻¹)
      rw [a3,mul_comm]
    have a5 : E.radial.op _ (D.tensor k fun p θ => ((G₂ p θ : ℝ) : ℂ)) p =
        E.radial.op _ (D.tensor k fun p θ => ((squared D.toFixedData
          (fun p θ => J p θ * (D.b p θ)⁻¹) p θ : ℝ) : ℂ)) p :=
      cap_congr E.radial fun θ => congrArg (fun x : ℝ =>
        TransportCap.power k (D.components p (D.w p θ)) (x : ℂ)) (a2 θ)
    rw [size_csmul D.toFixedData hp,a1,size_wave E.radial (square_smooth hJ) hp,a5]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hn0,
      Complex.norm_ofNat]
    linarith
  rw [e0]
  refine (size_add D.slab _ _).trans (add_le_add h1 ((size_add D.slab _ _).trans ?_))
  refine (add_le_add ((size_add D.slab _ _).trans (add_le_add h2 h3)) le_rfl).trans_eq ?_
  exact add_assoc _ _ _

end Rate

end Curvature.Optical.CapProducts
