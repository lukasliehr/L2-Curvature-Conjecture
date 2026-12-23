import Curvature.Aggregation.CapInputs.ScalarData
import Curvature.Aggregation.OrientedGram.CapGram
import Curvature.Aggregation.OrientedGram.SymbolPairing

/-!
# The cap fields of an ordered pair

For Lemma `st:p1-adjoint:identity`. For a real jointly smooth family `f` that vanishes off
`[0,S] × K₀` the cap field `V_σ = ∫_𝒜 e^{iλu_ω} a_ω f_ω η_σ(ω) h₀(ξ) dξ` converges absolutely at
every point of the closed slab, and it is a Borel function in `L²` of the spacetime volume. At every
point `V_ν conj V_ν'` is the section integral of the input `aa'FG`. A change of `h₀` on a null set
does not change the field at any point.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open CapInputs (compact_volumes pairDensity pairSection pairing slab_strongly)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (joint_continuousOn slabVolume sliceVolume)
open Slab (side)
open Spectral (angularMul annulus)

section Field

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-- The phase `λu_ω` at the frequency `ξ = λω`. -/
def rayPhase (P : SpherePhase D) (q : Event) (ξ : Space) : ℝ := ‖ξ‖ * P.phase (unit ξ) q

/-- The amplitude `a_ω f_ω` at the frequency `ξ = λω`. -/
def rayAmplitude (P : SpherePhase D) (f : Event → Sphere → ℝ) (q : Event) (ξ : Space) : ℝ :=
  Canonical.a P q (unit ξ) * f q (unit ξ)

/-- The cap field `V_σ(t,x) = ∫_𝒜 e^{iλu_ω} a_ω f_ω η_σ(ω) h₀(ξ) dξ`. -/
def nullField (P : SpherePhase D) (Λ : ℝ) (f : Event → Sphere → ℝ) (η : Sphere → ℝ)
    (v : Space → ℂ) : Event → ℂ :=
  capField Λ (rayPhase P) (rayAmplitude P f) (angularMul η v)

theorem nullField_apply (P : SpherePhase D) (Λ : ℝ) (f : Event → Sphere → ℝ) (η : Sphere → ℝ)
    (v : Space → ℂ) (q : Event) : nullField P Λ f η v q =
      ∫ ξ in annulus Λ, Complex.exp (Complex.I * ((‖ξ‖ * P.phase (unit ξ) q : ℝ) : ℂ)) *
        (((Canonical.a P q (unit ξ) * f q (unit ξ) : ℝ) : ℂ) * ((η (unit ξ) : ℂ) * v ξ)) := rfl

/-- A change of `h₀` on a null set preserves the cap field at every point, and also the absolute
convergence of its integral. -/
theorem nullField_change (P : SpherePhase D) (Λ : ℝ) (f : Event → Sphere → ℝ) (η : Sphere → ℝ)
    {v v' : Space → ℂ} (h : v =ᵐ[MeasureTheory.volume] v') (q : Event) :
    nullField P Λ f η v q = nullField P Λ f η v' q ∧
    (IntegrableOn (capIntegrand (rayPhase P) (rayAmplitude P f) (angularMul η v) q) (annulus Λ) ↔
      IntegrableOn (capIntegrand (rayPhase P) (rayAmplitude P f) (angularMul η v') q)
        (annulus Λ)) := by
  have h₁ : capIntegrand (rayPhase P) (rayAmplitude P f) (angularMul η v) q
      =ᵐ[volume.restrict (annulus Λ)]
        capIntegrand (rayPhase P) (rayAmplitude P f) (angularMul η v') q :=
    ae_restrict_of_ae (h.mono fun ξ hξ => by simp only [capIntegrand,angularMul,hξ])
  exact ⟨integral_congr_ae h₁,integrable_congr h₁⟩

end Field

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {P : SpherePhase D} {Λ δ : ℝ} {ν ν' : Sphere} {η η' : Sphere → ℝ} {v : Space → ℂ}
    {K₀ : Set Space} {f : Event → Sphere → ℝ}

/-- The phase and the amplitude are continuous on the closed slab times the annulus. -/
private theorem factors_continuous (hΛ : 0 < Λ) (hf : P.JointFunction f) :
    ContinuousOn (fun p : side (Icc 0 S) Space × Space => rayAmplitude P f p.1 p.2)
      (univ ×ˢ annulus Λ) ∧
    ContinuousOn (fun p : side (Icc 0 S) Space × Space => rayPhase P p.1 p.2)
      (univ ×ˢ annulus Λ) := by
  have hc {h : Event × Sphere → ℝ} (hh : ContinuousOn h (side (Icc 0 S) Space ×ˢ univ)) :
      ContinuousOn (fun p : side (Icc 0 S) Space × Space => h (p.1,unit p.2))
        (univ ×ˢ annulus Λ) :=
    hh.comp ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
      (unit_continuousOn.comp continuous_snd.continuousOn fun p hp => annulus_ne hΛ hp.2))
        fun p _ => ⟨p.1.2,mem_univ _⟩
  have hb : ContinuousOn (fun p : Event × Sphere => Canonical.a P p.1 p.2)
      (side (Icc 0 S) Space ×ˢ univ) :=
    (joint_continuousOn (PhaseSlab.joint_b (P := P))).inv₀ fun p hp =>
      (P.b_pos hp.1.1 (mem_univ p.2)).ne'
  exact ⟨(hc hb).mul (hc (joint_continuousOn hf)),
    (continuous_norm.comp continuous_snd).continuousOn.mul
      (hc (joint_continuousOn (PhaseSlab.joint_u (P := P))))⟩

/-- The points over `K₀` form a compact subset of the closed slab. -/
private theorem slab_compact (hK : IsCompact K₀) :
    IsCompact ((↑) ⁻¹' (Icc 0 S ×ˢ K₀) : Set (side (Icc 0 S) Space)) :=
  (isClosed_Icc.prod isClosed_univ).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_Icc.prod hK)

variable (w : CapWeights Λ δ ν ν' η η' v) (hK : IsCompact K₀) (hf : P.JointFunction f)
    (h₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → ∀ θ, f q θ = 0)
include w hK hf h₀

/-- At every point of the closed slab the integral of the cap field converges absolutely. The field
is Borel on the closed slab, bounded over `K₀` and zero off `K₀`. -/
theorem nullField_spec :
    (∀ q ∈ side (Icc 0 S) Space,
      IntegrableOn (capIntegrand (rayPhase P) (rayAmplitude P f) (angularMul η v) q)
        (annulus Λ)) ∧
    Measurable ((side (Icc 0 S) Space).restrict (nullField P Λ f η v)) ∧
    ∃ C, 0 ≤ C ∧ ∀ q ∈ side (Icc 0 S) Space,
      ‖nullField P Λ f η v q‖ ≤ K₀.indicator (fun _ => C) q.2 := by
  obtain ⟨hm,hψ⟩ := factors_continuous (P := P) w.scale hf
  obtain ⟨h₁,h₂,C,hC,h₃⟩ := cap_field_bound (X := side (Icc 0 S) Space)
    (m := fun x ξ => rayAmplitude P f x ξ) (ψ := fun x ξ => rayPhase P x ξ) w.scale
    (slab_compact (S := S) hK) hm hψ (fun x hx ξ _ => by
      change Canonical.a P x (unit ξ) * f x (unit ξ) = 0
      rw [h₀ x x.2 (fun h => hx ⟨x.2.1,h⟩),mul_zero]) w.single.2.1
    w.single.1.integrableOn
  refine ⟨fun q hq => h₁ ⟨q,hq⟩,h₂,C,hC,fun q hq => (h₃ ⟨q,hq⟩).trans_eq ?_⟩
  by_cases h : q.2 ∈ K₀
  · rw [indicator_of_mem h]
    exact indicator_of_mem (show (⟨q,hq⟩ : side (Icc 0 S) Space) ∈
      (↑) ⁻¹' (Icc 0 S ×ˢ K₀) from ⟨hq.1,h⟩) _
  · rw [indicator_of_notMem h]
    exact indicator_of_notMem (fun h' => h h'.2) _

/-- The cap field is in `L²` of the spacetime volume and of every slice. -/
theorem nullField_square : MemLp (nullField P Λ f η v) 2 (slabVolume D) ∧
    ∀ t ∈ Icc 0 S, MemLp (fun x => nullField P Λ f η v (t,x)) 2 (sliceVolume D t) := by
  obtain ⟨-,h₁,C,hC,h₂⟩ := nullField_spec w hK hf h₀
  obtain ⟨m₁,m₂⟩ := compact_volumes hS D hK
  constructor
  · refine (memLp_indicator_const 2 (measurableSet_Icc.prod hK.measurableSet) C
      (.inr m₁.ne)).mono (slab_strongly (slabVolume_mem D) h₁) ?_
    filter_upwards [slabVolume_mem D] with q hq
    refine (h₂ q ⟨hq,mem_univ _⟩).trans ((le_abs_self _).trans_eq ?_)
    rw [Real.norm_eq_abs]
    by_cases h : q.2 ∈ K₀
    · rw [indicator_of_mem h,indicator_of_mem (show q ∈ Icc 0 S ×ˢ K₀ from ⟨hq,h⟩)]
    · rw [indicator_of_notMem h,indicator_of_notMem fun h' => h h'.2]
  · intro t ht
    have h₃ : Measurable fun x : Space => (⟨(t,x),ht,mem_univ x⟩ : side (Icc 0 S) Space) :=
      measurable_prodMk_left.subtype_mk
    have h₄ : AEStronglyMeasurable (fun x => nullField P Λ f η v (t,x)) (sliceVolume D t) :=
      (h₁.comp h₃).aestronglyMeasurable
    have h₅ (x : Space) : ‖nullField P Λ f η v (t,x)‖ ≤ ‖K₀.indicator (fun _ => C) x‖ :=
      (h₂ (t,x) ⟨ht,mem_univ _⟩).trans (le_abs_self _)
    exact (memLp_indicator_const 2 hK.measurableSet C (.inr (m₂ t).ne)).mono h₄ (.of_forall h₅)

omit hK hf h₀ in
/-- At every point `V_ν conj V_ν'` is the section integral of the input `aa'FG`. -/
theorem input_section (f : Event → Sphere → ℝ) (q : Event) :
    pairSection P η η' v (inputRow P (fun q θ => (f q θ : ℂ)) fun q θ => (f q θ : ℂ)) q =
      nullField P Λ f η v q * conj (nullField P Λ f η' v q) := by
  have key {σ : Sphere} {κ : Sphere → ℝ} (hκ : ∀ ξ ∉ capAnnulus Λ δ σ, (κ (unit ξ) : ℂ) * v ξ = 0) :
      ∫ ξ, capIntegrand (rayPhase P) (rayAmplitude P f) (angularMul κ v) q ξ =
        nullField P Λ f κ v q := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
    rw [capIntegrand,angularMul,hκ ξ fun h => hξ h.1,mul_zero,mul_zero]
  rw [← key w.single.2.2,← key w.swap.single.2.2,← integral_conj,
    ← integral_prod_mul (fun ξ => capIntegrand (rayPhase P) (rayAmplitude P f) (angularMul η v) q ξ)
      fun ξ => conj (capIntegrand (rayPhase P) (rayAmplitude P f) (angularMul η' v) q ξ)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h₁ : conj (Complex.exp (Complex.I * (rayPhase P q z.2 : ℂ))) =
      Complex.exp (-(Complex.I * (rayPhase P q z.2 : ℂ))) := by
    rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul]
  have h₂ : Complex.exp (Complex.I *
      (Canonical.Φ P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ : ℂ)) =
        Complex.exp (Complex.I * (rayPhase P q z.1 : ℂ)) *
          Complex.exp (-(Complex.I * (rayPhase P q z.2 : ℂ))) := by
    rw [← Complex.exp_add,Canonical.Φ,rayPhase,rayPhase]
    push_cast
    ring_nf
  change pairDensity P η η' v _ q z = capIntegrand _ _ _ q z.1 * conj (capIntegrand _ _ _ q z.2)
  simp only [pairDensity,CapWeights.weight_split,capIntegrand,map_mul,h₁,h₂,Complex.conj_ofReal,
    inputRow,inputTerm,rayAmplitude,angularMul,Complex.ofReal_mul]
  ring

/-- `I[aa'FG] = ∫ V_ν conj V_ν' dμ₄`, with an absolutely convergent integral. -/
theorem input_pairing :
    Integrable (fun q => nullField P Λ f η v q * conj (nullField P Λ f η' v q)) (slabVolume D) ∧
    pairing P η η' v (slabVolume D)
        (inputRow P (fun q θ => (f q θ : ℂ)) fun q θ => (f q θ : ℂ)) =
      ∫ q, nullField P Λ f η v q * conj (nullField P Λ f η' v q) ∂slabVolume D := by
  have h₁ := (nullField_square w hK hf h₀).1
  have h₂ := (nullField_square w.swap hK hf h₀).1
  exact ⟨h₁.integrable_mul (q := 2) h₂.star,
    integral_congr_ae (.of_forall fun q => input_section w f q)⟩

end Curvature.Aggregation.OrientedGram
