import Curvature.Aggregation.PhaseTransport.Statement
import Curvature.Optical.CapProducts.RayTransport.Estimate

/-!
# The cap integrals as fields of the phase transport

For Theorem `st:a19-cap-products:ray`. The integrals `A^ν_{Jw^{⊗k}}h` are the spatial tensor fields
U of Lemma `st:aggregation:phase` for the weighted datum `η_ν h`, with the same length: in the
observer frame the components with a time index vanish. In the normal labels U and `𝐃_{nL_ν}U` are
continuous on the closed slab, and along the centre rays the derivative of `|U|²` is that of the
phase lemma.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation (normalIncrement)
open Aggregation.PhaseTransport (cx cx_apply kernel joint_kernel phase prodCov prodCov_apply
  radialDatum rate repC tensor_fibre fibre_integrable wave wave_spatial)
open Aggregation.Spectral (annulus annulus_support angularMul Datum field integrand integrand_apply
  integrand_origin synthesis synthesis_map)
open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab Buffer.FixedData
open PhaseSlab (pair pair_eq size size_nonneg size_sq)

section Operator

variable {q : FixedChoices} {S η : ℝ} {D : FixedData q S η} (E : CapDatum D) {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The cap integrals are the phase fields of the weighted datum. -/
theorem op_field (G : ℝ × Space → Sphere → V) (p : ℝ × Space) :
    E.op V G p = field D.phase G (angularMul E.χ E.h) p := by
  have hQ : Aggregation.Spectral.Support (annulus (2^D.j)) := annulus_support (by positivity)
  rw [field,synthesis,CapDatum.op,← integral_indicator hQ.compact.measurableSet]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ ∈ annulus (2^D.j)
  · have h0 : ξ ≠ 0 := fun h => hQ.origin (h ▸ hξ)
    rw [indicator_of_mem hξ,integrand_apply _ _ _ h0]
    rfl
  · rw [indicator_of_notMem hξ]
    by_cases h0 : ξ = 0
    · rw [h0,integrand_origin]
    · rw [integrand_apply _ _ _ h0,angularMul,E.datum.off ξ hξ,mul_zero,mul_zero,zero_smul]

/-- The datum `(λ/Λ)h` of the phase lemma. -/
theorem op_radial (G : ℝ × Space → Sphere → V) (p : ℝ × Space) :
    E.radial.op V G p = field D.phase G (radialDatum (2^D.j) (angularMul E.χ E.h)) p := by
  rw [op_field]
  refine congrArg (fun h => field D.phase G h p) (funext fun ξ => ?_)
  exact mul_left_comm _ _ _

theorem op_component {k : ℕ} {G : ℝ × Space → Sphere → PiLp 2 fun _ : Fin k → Fin 3 => ℂ}
    (hG : D.Amplitude G) {p : ℝ × Space} (hp : p ∈ region S) (I : Fin k → Fin 3) :
    E.op _ G p I = E.op ℂ (fun p θ => G p θ I) p :=
  ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin k → Fin 3 => ℂ) I).integral_comp_comm
    (E.op_class hG hp).1).symm

theorem weighted_annulus : Datum (annulus (2^D.j)) (angularMul E.χ E.h) :=
  (E.datum.angularMul (C := 1) E.borel fun θ => by
    rw [abs_of_nonneg (E.mem θ).1]
    exact (E.mem θ).2).1

variable {G : ℝ × Space → Sphere → ℝ} {k : ℕ} {p : ℝ × Space}

/-- The components of `w^{⊗k}` in the frame of the slices. -/
theorem kernel_components (p : ℝ × Space) (θ : Sphere) (I : Fin k → Fin 3) :
    cx (kernel D.phase (2^D.j) D.ν G p θ) (fun i => ((0:ℝ),D.frame.E (I i) p)) =
      D.tensor k (fun p θ => ((G p θ : ℝ) : ℂ)) p θ I := by
  have h1 (i : Fin 3) : D.slab.metric p (normalIncrement D.phase (2^D.j) θ D.ν p)
      ((0:ℝ),D.frame.E i p) = D.components p (D.w p θ) i := by
    rw [PhaseSlab.metric_slice,mul_zero,zero_add]
    rfl
  have h2 : kernel D.phase (2^D.j) D.ν G p θ (fun i => ((0:ℝ),D.frame.E (I i) p)) =
      G p θ * ∏ i, D.components p (D.w p θ) (I i) := by
    rw [kernel,_root_.smul_apply,prodCov_apply,smul_eq_mul]
    exact congrArg (G p θ * ·) (Finset.prod_congr rfl fun i _ => h1 (I i))
  rw [cx_apply,h2,FixedData.tensor,TransportCap.power_apply,smul_eq_mul,Complex.ofReal_mul,mul_comm]

/-- The components of the field U are those of the cap integral. -/
theorem wave_components (hG : D.phase.JointFunction G) (hp : p ∈ region S) (I : Fin k → Fin 3) :
    wave D.phase (2^D.j) D.ν G (angularMul E.χ E.h) p (fun i => ((0:ℝ),D.frame.E (I i) p)) =
      E.op _ (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) p I := by
  have hQ : Aggregation.Spectral.Support (annulus (2^D.j)) := annulus_support (by positivity)
  have hi := fibre_integrable D.phase
    (a := fun θ => cx (kernel (r := k) D.phase (2^D.j) D.ν G p θ)) (weighted_annulus E) hQ
      (cx.continuous.comp (tensor_fibre (joint_kernel D.phase (2^D.j) D.ν hG) hp.1)) hp.1
  let m : Fin k → ℝ × Space := fun i => ((0:ℝ),D.frame.E (I i) p)
  have h0 := synthesis_map (Aggregation.Spectral.value m) hi
  have h1 : wave D.phase (2^D.j) D.ν G (angularMul E.χ E.h) p m =
      synthesis (fun θ => D.phase.u (p.1,p.2,θ))
        (fun θ => cx (kernel D.phase (2^D.j) D.ν G p θ) m) (angularMul E.χ E.h) := h0
  change wave D.phase (2^D.j) D.ν G (angularMul E.χ E.h) p m = _
  rw [h1,op_component E (smooth_amplitude hG k) hp I,op_field,field]
  exact congrArg (fun a => synthesis (fun θ => D.phase.u (p.1,p.2,θ)) a (angularMul E.χ E.h))
    (funext fun θ => kernel_components p θ I)

/-- The field U has the length of the cap integral. -/
theorem size_wave (hG : D.phase.JointFunction G) (hp : p ∈ region S) :
    size D.slab p (wave (r := k) D.phase (2^D.j) D.ν G (angularMul E.χ E.h) p) =
      ‖E.op _ (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) p‖ := by
  have hQ : Aggregation.Spectral.Support (annulus (2^D.j)) := annulus_support (by positivity)
  refine (sq_eq_sq₀ (size_nonneg _ _) (norm_nonneg _)).mp ?_
  rw [← frameArray_norm D hp,EuclideanSpace.norm_sq_eq,PiLp.norm_sq_eq_of_L2]
  refine (Fintype.sum_of_injective (fun (I : Fin k → Fin 3) i => (I i).succ)
    (fun I I' h => funext fun i => Fin.succ_injective _ (congrFun h i)) _ _
      (fun I hI => ?_) fun I => ?_).symm
  · have h1 : ∃ i, I i = 0 := by
      by_contra hn
      push Not at hn
      exact hI ⟨fun i => (I i).pred (hn i),funext fun i => Fin.succ_pred _ _⟩
    obtain ⟨i,hi⟩ := h1
    have h2 : wave D.phase (2^D.j) D.ν G (angularMul E.χ E.h) p
        (fun i => D.frame.vec (I i) p) = 0 :=
      wave_spatial (D := D.slab) hp.1 hG (weighted_annulus E) hQ ⟨i,by rw [hi]; rfl⟩
    change ‖wave D.phase (2^D.j) D.ν G (angularMul E.χ E.h) p
      (fun i => D.frame.vec (I i) p)‖ ^ 2 = 0
    rw [h2,norm_zero,zero_pow two_ne_zero]
  · exact congrArg (‖·‖ ^ 2) (wave_components E hG hp I).symm

end Operator

section Continuity

variable {S : ℝ} {hS : 0 < S} {r : ℕ} {U : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℂ}

/-- In the normal labels a field with continuous components is continuous on the slab. -/
theorem chart_continuousOn (h : ∀ χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space,
    ContinuousOn (repC χ U) (NormalSlab.region (Time.Domain.closedInterval hS) χ)) :
    ContinuousOn U (region S) := by
  refine ((h _ (chart_mem_maximalAtlas (I := 𝓘(ℝ,Space)) (0:Space))).mono
    fun z hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _,mem_univ _⟩).congr fun z _ => ?_
  change U z = (U z).compContinuousLinearMap fun _ => (frame (preferred z) z).inverse
  rw [PositivePhase.frame_id,ContinuousLinearMap.inverse_id]
  rfl

end Continuity

section Rays

variable {q : RayChoices} {S η : ℝ} (D : RayData q S η) (E : CapDatum D.toFixedData)
  {J : ℝ × Space → Sphere → ℝ} (hJ : D.phase.JointFunction J) (k : ℕ)
include hJ

/-- Both fields of the phase lemma are continuous on the closed slab. -/
theorem fields_continuousOn :
    ContinuousOn (wave (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h)) (region S) ∧
      ContinuousOn (rate (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h)) (region S) := by
  have h := (phase D.phase D.ν (one_le_pow₀ one_le_two : (1:ℝ) ≤ 2^D.j) k E.borel
    ⟨1,fun θ => by rw [abs_of_nonneg (E.mem θ).1]; exact (E.mem θ).2⟩ E.datum hJ).1
  exact ⟨chart_continuousOn (hS := D.pos) fun χ hχ => (h χ hχ).1,
    chart_continuousOn (hS := D.pos) fun χ hχ => (h χ hχ).2⟩

/-- The derivative of the squared length along a centre ray. -/
theorem ray_derivative (x₀ : Space) {t : ℝ} (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => size D.slab (D.rayPoint D.ν x₀ s)
      (wave (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h) (D.rayPoint D.ν x₀ s)) ^ 2)
      (2 * pair D.slab (D.rayPoint D.ν x₀ t)
        (rate (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h) (D.rayPoint D.ν x₀ t))
        (wave (r := k) D.phase (2^D.j) D.ν J (angularMul E.χ E.h) (D.rayPoint D.ν x₀ t))) t := by
  have h1 := ((D.charts.rayPoint_spec (ν := D.ν) x₀).2.2 t ⟨ht.1.le,ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have h2 : HasMFDerivAt 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Space)) (D.rayPoint D.ν x₀) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (D.slab.n (D.rayPoint D.ν x₀ t) •
        D.phase.L (D.rayPoint D.ν x₀ t) D.ν)) := by
    have a1 : HasFDerivAt (fun s => (D.rayPoint D.ν x₀ s).1) _ t := h1.hasFDerivAt.fst
    have a2 : HasFDerivAt (fun s => (D.rayPoint D.ν x₀ s).2) _ t := h1.hasFDerivAt.snd
    exact (a1.hasMFDerivAt.prodMk a2.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext_ring rfl)
  have hi : (D.rayPoint D.ν x₀ t).1 ∈ interior (Time.Domain.closedInterval D.pos).carrier := by
    change t ∈ interior (Icc 0 S)
    rwa [interior_Icc]
  have h4 := (phase D.phase D.ν (one_le_pow₀ one_le_two : (1:ℝ) ≤ 2^D.j) k E.borel
    ⟨1,fun θ => by rw [abs_of_nonneg (E.mem θ).1]; exact (E.mem θ).2⟩ E.datum hJ).2.2
      (D.rayPoint D.ν x₀) t hi h2
  rwa [PhaseSlab.hermitian_re] at h4

end Rays

end Curvature.Optical.CapProducts
