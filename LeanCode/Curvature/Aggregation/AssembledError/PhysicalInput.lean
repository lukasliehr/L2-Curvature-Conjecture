import Curvature.Aggregation.AssembledError.HalfWaves
import Curvature.Aggregation.AssembledError.Sources
import Curvature.Aggregation.SpectralSum.PhysicalOperators

/-!
# The input for the error assembly from a physical datum

For `st:a20-physical-error:estimate`. A cutoff in the labels is a factor of the operators, hence
`T_{m,r} = U_{m,r} + E_{m,r}` with measurable lengths. On data in `1 ≤ λ ≤ L` the exterior lemma
bounds `E_{m,r}` through a Borel representative on `1/2 ≤ λ ≤ L + 1`, which allows `L = 1`. A bound
of `U_{m,r}` with the constant `C_loc` then gives the input `st:fm147-1:assembly-input` of the phase
`u₋` at every `K` above `1`, `C_phys^ang`, `C_loc` and `C_E`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PhysicalData

open Angular (Space Sphere)
open AssembledError
open Optical.Lapse.FixedExterior (AnnulusDatum annulus annulus_closed operator ratio symbol)
open Optical.NormalData (Sign minus plus)
open Optical.PhaseSlab (size size_add size_nonneg size_smul)
open Strichartz (Annular spectralNorm)

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B} {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η)
    {h : Space → ℂ} {m r : ℕ}

/-- A class with values zero off `1 ≤ λ ≤ L` has a Borel representative on `1/2 ≤ λ ≤ L + 1`. -/
theorem exists_annulus_datum (hh : MemLp h 2 volume) {L : ℝ} (hL : 1 ≤ L)
    (hs : ∀ᵐ ξ, ξ ∉ {ξ : Space | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ L} → h ξ = 0) :
    ∃ g : Space → ℂ, AnnulusDatum (1/2) (L+1) g ∧ g =ᵐ[volume] h := by
  have hA : MeasurableSet (annulus (1/2) (L+1)) := (annulus_closed _ _).measurableSet
  have he : (annulus (1/2) (L+1)).indicator (hh.1.mk h) =ᵐ[volume] h := by
    filter_upwards [hh.1.ae_eq_mk,hs] with ξ h₁ h₂
    by_cases hξ : ξ ∈ annulus (1/2) (L+1)
    · rw [indicator_of_mem hξ,h₁]
    · rw [indicator_of_notMem hξ,h₂ fun h₃ => hξ ⟨by linarith [h₃.1],by linarith [h₃.2]⟩]
  refine ⟨_,⟨by norm_num,by linarith,?_,fun ξ hξ => ?_,hh.ae_eq he.symm⟩,he⟩
  · exact hh.1.stronglyMeasurable_mk.measurable.indicator hA
  · by_contra h₁
    exact hξ (indicator_of_notMem h₁ _)

/-- A real cutoff in the labels is a factor of the operator. -/
theorem cutoff_operator (q : Space → ℝ) (m r : ℕ) (h : Space → ℂ) (x : ℝ × Space) :
    operator D.datum.slab (D.datum.u minus) (fun y => (q y : ℂ)) m r h x =
      q x.2 • D.fullOp m r h x := by
  have h₁ := D.synth_smul (q x.2 : ℂ) (D.tensorAmp (fun x θ => (1:ℂ) * (D.wave x θ : ℂ) *
    (((D.b x θ - 1) ^ m : ℝ) : ℂ)) r) h x
  rw [← D.operator_synth (fun _ => 1)] at h₁
  rw [D.operator_synth]
  refine (D.synth_amplitude (fun θ => ?_) h).trans (h₁.trans (ContinuousMultilinearMap.ext
    fun v => (Complex.real_smul (x := q x.2) (z := D.fullOp m r h x v)).symm))
  simp only [SignedPrefix.tensorAmp,one_mul]
  rw [mul_assoc]
  exact mul_smul (β := (ℝ × Space) [×r]→L[ℝ] ℂ) _ _ _

/-- The lengths of `U_{m,r}h` and `E_{m,r}h` are `χ₀` and `|1-χ₀|` times the one of `T_{m,r}h`. -/
theorem cutoff_lengths (m r : ℕ) (h : Space → ℂ) (x : ℝ × Space) :
    size D.datum.slab x (D.innerOp m r h x) =
        |C.χ₀ x.2| * size D.datum.slab x (D.fullOp m r h x) ∧
      size D.datum.slab x (D.outerOp m r h x) =
        |1 - C.χ₀ x.2| * size D.datum.slab x (D.fullOp m r h x) :=
  ⟨(congrArg _ (D.cutoff_operator C.χ₀ m r h x)).trans (size_smul _ _ _),
    (congrArg _ (D.cutoff_operator (fun y => 1 - C.χ₀ y) m r h x)).trans (size_smul _ _ _)⟩

/-- The lengths of the three outputs are measurable for `dV₀`. -/
theorem output_lengths (h₁ : Integrable h volume)
    (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume) (m r : ℕ) :
    AEMeasurable (fun x => size D.datum.slab x (D.fullOp m r h x)) D.dV₀ ∧
      AEMeasurable (fun x => size D.datum.slab x (D.innerOp m r h x)) D.dV₀ ∧
      AEMeasurable (fun x => size D.datum.slab x (D.outerOp m r h x)) D.dV₀ := by
  have he : ∀ x, D.fullOp m r h x =
      Spectral.field D.phase (symbol D.datum.slab D.phase.u (fun _ => 1) m r) h x := fun x => by
    rw [fullOp,← D.phase_fun]
    rfl
  have h₃ : AEMeasurable (fun x => size D.datum.slab x (D.fullOp m r h x)) D.dV₀ :=
    (output_measurable D.phase (symbol_section D.phase m r) h₁ h₂).congr
      (.of_forall fun x => congrArg _ (he x).symm)
  have hχ : Measurable fun x : ℝ × Space => C.χ₀ x.2 :=
    C.smooth.continuous.measurable.comp measurable_snd
  have ha (q : ℝ × Space → ℝ) (hq : Measurable q) : Measurable fun x => |q x| :=
    continuous_abs.measurable.comp hq
  refine ⟨h₃,?_,?_⟩
  · refine AEMeasurable.congr ((ha _ hχ).aemeasurable.mul h₃) (.of_forall fun x => ?_)
    exact (D.cutoff_lengths m r h x).1.symm
  · refine AEMeasurable.congr ((ha (fun x => 1 - C.χ₀ x.2)
      (measurable_const.sub hχ)).aemeasurable.mul h₃) (.of_forall fun x => ?_)
    exact (D.cutoff_lengths m r h x).2.symm

/-- The bound of `T_{m,r}` on `1 ≤ λ ≤ L` from the one of `U_{m,r}` and the exterior lemma. -/
theorem full_bound (hη : η ≤ C.ηe) (hr : r ≤ 1) {L Cloc : ℝ} (hL : 1 ≤ L)
    (hh : MemLp h 2 volume) (hs : ∀ᵐ ξ, ξ ∉ {ξ : Space | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ L} → h ξ = 0)
    (hC : 0 ≤ Cloc) (hU : eLpNorm (fun x => size D.datum.slab x (D.innerOp m r h x)) 2 D.dV₀ ≤
      ENNReal.ofReal (Cloc * D.e m) * eLpNorm h 2 volume) :
    eLpNorm (fun x => size D.datum.slab x (D.fullOp m r h x)) 2 D.dV₀ ≤
      ENNReal.ofReal ((Cloc + C.Ce) * D.e m) * eLpNorm h 2 volume := by
  obtain ⟨g,d,he⟩ := exists_annulus_datum hh hL hs
  have h₀ : Annular h := annular_iff.mpr ⟨hh,1,L,one_pos,hL,hs⟩
  have h₁ : Integrable h volume := h₀.integrable
  have h₂ := annular_moment h₀
  have hE : eLpNorm (fun x => size D.datum.slab x (D.outerOp m r h x)) 2 D.dV₀ ≤
      ENNReal.ofReal (C.Ce * D.e m) * eLpNorm h 2 volume := by
    have h₃ : D.outerOp m r h = D.outerOp m r g := funext fun x =>
      Optical.Lapse.FixedExterior.synthesis_congr _ _ he.symm
    rw [h₃,← eLpNorm_congr_ae he]
    refine (D.exterior_estimate hη m hr d).2.trans_eq ?_
    rw [SignedPrefix.e,mul_assoc,ratio]
  obtain ⟨-,h₄,h₅⟩ := D.output_lengths h₁ h₂ m r
  refine (norm_triangle_ae ((flatVolume_ae D.datum.slab).mono fun x hx => ?_) h₄ h₅).trans ?_
  · rw [abs_of_nonneg (size_nonneg _ _),D.full_split hx.1 h₁]
    exact size_add _ _ _
  · refine (add_le_add hU hE).trans_eq ?_
    have h₆ := (D.e_pos m).le
    rw [← add_mul,← ENNReal.ofReal_add (mul_nonneg hC h₆) (mul_nonneg C.witness.constant.le h₆),
      add_mul]

/-- The physical datum with its minus phase is an input of `st:fm147-1:assembly-input` at every `K`
above `1`, `C_phys^ang`, the localized constant and the exterior constant. -/
theorem full_input {K Cloc : ℝ} (hη : η ≤ C.tests.ηsym) (hη' : η ≤ C.ηe) (hK : C.tests.phys ≤ K)
    (hC : 0 ≤ Cloc) (hCK : Cloc ≤ K) (hE : C.Ce ≤ K)
    (hU : ∀ m r : ℕ, r ≤ 1 → ∀ L : ℝ, 1 ≤ L → ∀ h : Space → ℂ, MemLp h 2 volume →
      (∀ᵐ ξ, ξ ∉ {ξ : Space | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ L} → h ξ = 0) →
        eLpNorm (fun x => size D.datum.slab x (D.innerOp m r h x)) 2 D.dV₀ ≤
          ENNReal.ofReal (Cloc * D.e m) * eLpNorm h 2 volume) :
    FullFrequencyInput D.opticalSlab K η where
  time_le := D.datum.le_one
  lapse := D.lapse
  eta := D.size
  constant := hC.trans hCK
  beta t ht x θ := D.near (t,x) ht θ
  coefficient := ((D.bounds hη).mono hK).wave_le
  moments m r hr h hh hs := by
    obtain ⟨L,hL,hs⟩ := hs
    have h₁ := D.full_bound hη' hr hL hh hs hC (hU m r hr L hL h hh hs)
    have h₂ : ENNReal.ofReal ((Cloc + C.Ce) * D.e m) ≤
        ENNReal.ofReal (2 * K * η * (1/64) ^ m) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [SignedPrefix.e,mul_assoc (2*K)]
      exact mul_le_mul_of_nonneg_right (by linarith) (D.e_pos m).le
    simp only [fullOp,← D.phase_fun] at h₁
    exact h₁.trans (mul_le_mul_left h₂ _)

end Curvature.Aggregation.PhysicalData
