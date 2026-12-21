import Curvature.Sharp.Majorant.Continuity
import Curvature.Sharp.Setting.Mixed
import Curvature.Sharp.Resolution.Action
import Curvature.Fourier.TimeSlices.Integrate

/-!
# Integral majorants and the planar Bochner primitive

Lemma `st:sharp-a:majorant` (c). The equality is in the spatial
Hilbert space at each time. The same proof applies to a scalar
input and to a finite list.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp

open Fourier.ProductL2 (slice)
open Fourier.TimeSlices (integrate_joint)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [SeparableSpace E] {T : ℝ} {f : ℝ × X → E}

attribute [local instance] InnerProductSpace.complexToReal

theorem primitive_integral (hf : StronglyMeasurable f) (h : tx T 1 2 f < ⊤)
    (t : ℝ) :
    primitiveLp hf ((majorant_two T hf).trans_lt h) t =
      ∫ s in Icc 0 t, slice volume f s ∂time T := by
  obtain ⟨hm,_,he⟩ := tx_two_slice le_rfl hf h
  have hi : IntegrableOn (slice volume f) (Icc 0 t) (time T) :=
    (memLp_one_iff_integrable.mp hm).integrableOn
  have h₀ := (majorant_two T hf).trans_lt h
  have hb := integrate_joint (μ := (time T).restrict (Icc 0 t)) hi hf
    (ae_restrict_of_ae (he.mono fun _ hx => hx.2.symm))
  apply Lp.ext
  refine (primitiveLp_ae hf h₀ t).trans (EventuallyEq.trans ?_ hb.2.2)
  exact (inner_finite (by norm_num : (1:ℝ≥0∞) ≤ 2) (measurable_majorant T hf) h₀).mono
    fun _ hx => primitive_eq hx t

theorem project_primitive (C : Cutoff) (k : ℕ) (hf : StronglyMeasurable f)
    (h : tx T 1 2 f < ⊤) (t : ℝ) :
    project C k (primitiveLp hf ((majorant_two T hf).trans_lt h) t) =
      ∫ s in Icc 0 t, project C k (slice volume f s) ∂time T := by
  have hi : IntegrableOn (slice volume f) (Icc 0 t) (time T) :=
    (memLp_one_iff_integrable.mp (tx_two_slice le_rfl hf h).1).integrableOn
  rw [primitive_integral hf h]
  exact ((project C k).integral_comp_comm hi).symm

theorem majorant_estimates (C : Cutoff) (T : ℝ) (hf : StronglyMeasurable f) (p : ℝ≥0∞) :
    StronglyMeasurable (primitive T f) ∧ (∀ t x, ‖primitive T f (t,x)‖ₑ ≤ majorant T f x) ∧
    (⨆ t ∈ Icc 0 T, eLpNorm (fun x => primitive T f (t,x)) p volume) ≤
      eLpNorm (majorant T f) p volume ∧
    xt T 2 ⊤ (primitive T f) ≤ eLpNorm (majorant T f) 2 volume ∧
    eLpNorm (majorant T f) 2 volume ≤ tx T 1 2 f ∧
    eLpNorm (majorant T f) 1 volume = eLpNorm f 1 (slab T) ∧
    ∀ h : tx T 1 2 f < ⊤, ∀ k t, project C k (primitiveLp hf
      ((majorant_two T hf).trans_lt h) t) = ∫ s in Icc 0 t, project C k (slice volume f s) ∂time T :=
  ⟨primitive_measurable T hf,primitive_bound T f,primitive_sup T f p,primitive_mixed T f 2,
    majorant_two T hf,majorant_one T hf,fun h k => project_primitive C k hf h⟩

end Curvature.Sharp
