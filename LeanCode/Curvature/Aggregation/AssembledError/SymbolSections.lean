import Curvature.Aggregation.AssembledError.Symbols

/-!
# The symbols `cβ^m N^{⊗r}` as admissible amplitudes

For `st:fm147-1:assembly-input` and `st:active-error:assembled:theorem`. The symbols of the
operators `T_{m,r}` and the complex tensor of the covector `dc` are jointly Borel and bounded in
the angle. Their lengths are `|c||β|^m` and `|dc|`. Under the assembly input the own norms are at
most `Kη(κ/2)^m` and `Kη`.
-/

open Filter Manifold MeasureTheory Set IsManifold Module
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Space Sphere)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (frame)
open Optical.Lapse.FixedExterior (power power_apply power_continuous symbol)
open Optical.PhaseSlab (OpticalSlab adapted_frame exists_slice_frame face face_ae
  joint_b joint_continuousOn size size_nonneg size_sq)
open TensorCoarea (TensorSection)

/-- The complex tensor of a real covector has the length of the covector. -/
theorem covector_length {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {D : NormalSlab J E M} {p : ℝ × M} (hp : p.1 ∈ J.carrier)
    (Z : ℝ × E →L[ℝ] ℝ) :
    size D p (covTensor (Complex.ofRealCLM.comp Z)) = size D p (one Z) := by
  obtain ⟨c,hc⟩ := exists_slice_frame D hp
  obtain ⟨b,-,-,hb⟩ := adapted_frame D hp hc
  refine (sq_eq_sq₀ (size_nonneg D _) (size_nonneg D _)).mp ?_
  rw [size_sq D hp hb,size_sq D hp hb]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  exact Complex.norm_real _

section Phase

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] {D : NormalSlab J Space M}
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) {p : ℝ × M}

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
/-- The symbol of `T_{m,r}` is `cβ^m N^{⊗r}` with the normal lowered. -/
theorem symbol_eq (m r : ℕ) (p : ℝ × M) (θ : Sphere) : symbol D P.u (fun _ => 1) m r p θ =
    ((boxAmplitude D P.u (p.1,p.2,θ) * (P.b p θ - 1) ^ m : ℝ) : ℂ) •
      power r (D.metric p (P.N p θ)) := by
  rw [Complex.ofReal_mul]
  change ((1:ℂ) * ((boxAmplitude D P.u (p.1,p.2,θ) : ℝ) : ℂ) *
    (((P.b p θ - 1) ^ m : ℝ) : ℂ)) • power r (D.metric p (P.N p θ)) = _
  rw [one_mul]

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
/-- The powers of `β` in the symbol. -/
theorem symbol_power (m r : ℕ) (p : ℝ × M) (θ : Sphere) :
    (((P.b p θ - 1) ^ m : ℝ) : ℂ) • symbol D P.u (fun _ => 1) 0 r p θ =
      symbol D P.u (fun _ => 1) m r p θ := by
  rw [symbol_eq,symbol_eq,smul_smul,← Complex.ofReal_mul,pow_zero,mul_one,mul_comm]

/-- The symbol `cβ^m N^{⊗r}` has the length `|c||β|^m`. -/
theorem symbol_length (hp : p.1 ∈ J.carrier) (m r : ℕ) (θ : Sphere) :
    size D p (symbol D P.u (fun _ => 1) m r p θ) =
      |P.b p θ - 1| ^ m * |boxAmplitude D P.u (p.1,p.2,θ)| := by
  rw [symbol_eq,size_ofReal,power_length P hp,mul_one,abs_mul,abs_pow,mul_comm]

theorem lapse_chart_continuous {χ : OpenPartialHomeomorph M Space} :
    Continuous fun z : ↥(J.carrier ×ˢ χ.source) × Sphere => P.b z.1.1 z.2 :=
  (joint_continuousOn (P := P) joint_b).comp_continuous
    (f := fun z : ↥(J.carrier ×ˢ χ.source) × Sphere => ((z.1.1,z.2) : (ℝ × M) × Sphere))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun z => ⟨⟨z.1.2.1,mem_univ _⟩,mem_univ _⟩

theorem symbol_continuous (hp : p.1 ∈ J.carrier) (m r : ℕ) :
    Continuous fun θ => symbol D P.u (fun _ => 1) m r p θ := by
  have h₁ : Continuous fun θ => boxAmplitude D P.u (p.1,p.2,θ) :=
    param_continuous (boxAmplitude_param (D := D) (phase_param P)) hp
  have h₂ : Continuous fun θ => P.b p θ :=
    (joint_continuousOn (P := P) joint_b).comp_continuous
      (f := fun θ : Sphere => ((p,θ) : (ℝ × M) × Sphere)) (Continuous.prodMk_right p)
      fun θ => ⟨⟨hp,mem_univ _⟩,mem_univ _⟩
  have h₃ : Continuous fun θ => boxAmplitude D P.u (p.1,p.2,θ) * (P.b p θ - 1) ^ m :=
    h₁.mul ((h₂.sub continuous_const).pow m)
  refine ((Complex.continuous_ofReal.comp h₃).smul
    ((power_continuous r).comp (normal_angle_continuous P hp))).congr fun θ => ?_
  exact (symbol_eq P m r p θ).symm

/-- The symbol `cβ^m N^{⊗r}` is an admissible amplitude. -/
theorem symbol_section [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] (m r : ℕ) :
    TensorSection D univ (symbol D P.u (fun _ => 1) m r) where
  borel χ hχ v := by
    have h₁ := param_chart_continuous (boxAmplitude_param (D := D) (phase_param P)) hχ
    have h₂ := lapse_chart_continuous P (χ := χ)
    have h₃ : Continuous fun z : ↥(J.carrier ×ˢ χ.source) × Sphere =>
        ∏ i, D.metric z.1.1 (P.N z.1.1 z.2) ((frame χ z.1.1).inverse (v i)) :=
      continuous_finsetProd _ fun i _ => normal_chart_continuous P hχ (v i)
    have h₅ := h₁.mul ((h₂.sub (continuous_const (y := (1:ℝ)))).pow m)
    have h₄ := chart_borel ((Complex.continuous_ofReal.comp h₅).mul
      (Complex.continuous_ofReal.comp h₃))
    refine (congrArg Measurable (funext fun z => ?_)).mp h₄
    exact (congrArg (fun F : (ℝ × Space) [×r]→L[ℝ] ℂ => F fun i => (frame χ z.1.1).inverse (v i))
      (symbol_eq P m r z.1.1 z.2.1)).symm
  bounded t ht x := size_bounded (p := (t,x)) ht (symbol_continuous P ht m r)

end Phase

namespace FullFrequencyInput

variable {S : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {Q : OpticalSlab S M} {K η : ℝ} (I : FullFrequencyInput Q K η)
include I

/-- The own norms of the symbols are at most `Kη(κ/2)^m`. -/
theorem symbol_own (m r : ℕ) :
    tensorOwn Q.phase (symbol Q.slab Q.phase.u (fun _ => 1) m r) ≤
      ENNReal.ofReal (K * η * (1/64/2) ^ m) := by
  refine tensorOwn_le Q.phase fun θ v => ?_
  have h₁ : eLpNorm (fun p => size Q.slab p (symbol Q.slab Q.phase.u (fun _ => 1) m r p θ)) 2
      (face Q.phase v θ) ≤ ENNReal.ofReal ((1/64/2) ^ m) *
        eLpNorm (fun p => waveSymbol Q p θ) 2 (face Q.phase v θ) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
    refine (face_ae Q.phase (mem_univ θ) v).mono fun p hp => ?_
    have hq : p.1 ∈ Icc 0 S := hp.1
    rw [Real.norm_of_nonneg (size_nonneg _ _),symbol_length Q.phase hq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (I.beta p.1 hq p.2 θ) m) (abs_nonneg _)
  have h₂ : eLpNorm (fun p => waveSymbol Q p θ) 2 (face Q.phase v θ) ≤ ENNReal.ofReal (K * η) := by
    refine le_trans ?_ I.own_le
    rw [← eLpNorm_enorm]
    exact le_iSup₂_of_le θ v le_rfl
  refine (h₁.trans (mul_le_mul_right h₂ _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),mul_comm]

/-- The own norm of dc is at most Kη. -/
theorem covector_own : tensorOwn Q.phase (fun p θ => covTensor (covectorAmplitude
    (Time.Domain.closedInterval Q.pos) (boxAmplitude Q.slab Q.phase.u) (p.1,p.2,θ))) ≤
      ENNReal.ofReal (K * η) := by
  refine tensorOwn_le Q.phase fun θ v => ?_
  refine le_trans ?_ I.own_diff_le
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le θ v le_rfl)
  rw [eLpNorm_enorm]
  refine eLpNorm_congr_ae ((face_ae Q.phase (mem_univ θ) v).mono fun p hp => ?_)
  exact covector_length (D := Q.slab) (p := p) hp.1 (waveDiff Q p θ)

end FullFrequencyInput

end Curvature.Aggregation.AssembledError
