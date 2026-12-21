import Curvature.Analysis.OperatorBackground
import Curvature.Sobolev.Fourier
import Curvature.Parabolic.Background.Bochner
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Hilbert space conventions and closed range

Definition 9.1 (`st:operator-a:conventions`) and Proposition 9.10
(`sc:operator:closed-range`). Use the same first-linear pairing as
for the Fourier conventions. The inverse is initially defined only
on the range with its inherited norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology
noncomputable section

namespace Curvature.Operator
open Sobolev (pairing)

variable {𝕜 H G E F : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem norm_pairing (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (x : E) :
    ‖x‖ = √(RCLike.re (pairing 𝕜 x x)) := norm_eq_sqrt_re_inner (𝕜 := 𝕜) x

theorem unit_ball [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (A : E →L[𝕜] F) :
    IsLUB ((fun x => ‖A x‖) '' Metric.closedBall (0:E) 1) ‖A‖ := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (A.le_opNorm_of_le (mem_closedBall_zero_iff.mp hx)).trans_eq (mul_one _)
  · intro r hr
    have hz : 0 ≤ r := (norm_nonneg (A 0)).trans
      (hr ⟨0,mem_closedBall_zero_iff.mpr (by simp),rfl⟩)
    exact ContinuousLinearMap.opNorm_le_of_unit_norm hz fun x hx =>
      hr ⟨x,mem_closedBall_zero_iff.mpr hx.le,rfl⟩

theorem basic [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (A : E →L[𝕜] F) :
    (∀ x, ContinuousLinearMap.id 𝕜 E x = x) ∧
    (∀ x, x ∈ A.ker ↔ A x = 0) ∧ (∀ y, y ∈ A.range ↔ ∃ x, A x = y) :=
  ⟨fun _ => rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem perpendicular (S : Set H) (y : H) :
    y ∈ (Submodule.span 𝕜 S)ᗮ ↔ ∀ x ∈ S, pairing 𝕜 x y = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun h x hx => h _ (Submodule.subset_span hx),?_⟩
  intro h x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact inner_zero_right _
  | add x z _ _ hx hz => rw [inner_add_right,hx,hz,zero_add]
  | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]

theorem projection [CompleteSpace H] (K : Submodule 𝕜 H) (hK : IsClosed (K : Set H)) :
    CompleteSpace K ∧ (∀ u : K, ‖K.subtypeL u‖ = ‖u‖) ∧
    ∃ P : H →L[𝕜] K, ‖P‖ ≤ 1 ∧ ∀ x, x - K.subtypeL (P x) ∈ Kᗮ ∧
      ‖K.subtypeL (P x)‖ = ‖P x‖ ∧ ‖P x‖ ≤ ‖x‖ := by
  letI : CompleteSpace K := OperatorBackground.closed_complete K hK
  obtain ⟨_,hP,he⟩ := OperatorBackground.projection K
  exact ⟨inferInstance, fun _ => rfl, K.orthogonalProjectionOnto,hP,
    fun x => ⟨(he x).1,rfl,(he x).2.1⟩⟩

section Representatives

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem representative {f : X → 𝕜} (hf : AEStronglyMeasurable f μ) :
    StronglyMeasurable (hf.mk f) ∧ Measurable (hf.mk f) ∧ f =ᵐ[μ] hf.mk f :=
  ⟨hf.stronglyMeasurable_mk,hf.stronglyMeasurable_mk.measurable,hf.ae_eq_mk⟩

theorem classes {p : ℝ≥0∞} (hp : 1 ≤ p) (f : X → E) :
    (MemLp f p μ ↔ AEStronglyMeasurable f μ ∧ eLpNorm f p μ < ⊤) ∧
    (p < ⊤ → eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) ∧
    (p = ⊤ → eLpNorm f p μ = essSup (fun x => ‖f x‖ₑ) μ) :=
  ⟨Iff.rfl, fun h => Parabolic.extended_norm_finite hp h f,
    fun h => h.symm ▸ Parabolic.extended_norm_top f⟩

theorem scalar_pair (f g : Lp 𝕜 2 μ) :
    pairing 𝕜 f g = ∫ x, f x * star (g x) ∂μ := by
  rw [pairing,L2.inner_def]
  simp only [RCLike.inner_apply]
  rfl

end Representatives

/-- The two clauses use the same subspace. The operator norm estimate
also holds if the domain is the zero space. -/
theorem closed_range [CompleteSpace H] [CompleteSpace G] (A : H →L[𝕜] G) {c : ℝ}
    (hc : 0 < c) (hl : ∀ x, c * ‖x‖ ≤ ‖A x‖) :
    Function.Injective A ∧ IsClosed (Set.range A) ∧
    (∃ e : H ≃L[𝕜] A.range, (∀ x, (e x).val = A x) ∧
      (∀ y, ‖e.symm y‖ ≤ c⁻¹ * ‖y‖) ∧ ‖e.symm.toContinuousLinearMap‖ ≤ c⁻¹) ∧
    (Function.Surjective A ↔ A.rangeᗮ = ⊥) := by
  have hh (x : H) : ‖x‖ ≤ c⁻¹ * ‖A x‖ := by
    rw [← div_eq_inv_mul,le_div_iff₀ hc,mul_comm]
    exact hl x
  have hi : Function.Injective A :=
    (AddMonoidHomClass.antilipschitz_of_bound A (K := ⟨c⁻¹,inv_nonneg.mpr hc.le⟩) hh).injective
  have hr := OperatorBackground.closed_range A (inv_nonneg.mpr hc.le) hh
  let e := A.equivRange hi hr
  have he (x : H) : (e x).val = A x := rfl
  have hu (y : A.range) : ‖e.symm y‖ ≤ c⁻¹ * ‖y‖ := by
    have h := hh (e.symm y)
    rw [← he,e.apply_symm_apply] at h
    exact h
  letI : CompleteSpace A.range := hr.completeSpace_coe
  refine ⟨hi,hr,⟨e,he,hu,e.symm.toContinuousLinearMap.opNorm_le_bound
    (inv_nonneg.mpr hc.le) hu⟩,?_⟩
  rw [Submodule.orthogonal_eq_bot_iff]
  exact LinearMap.range_eq_top (f := A.toLinearMap) |>.symm

end Curvature.Operator
