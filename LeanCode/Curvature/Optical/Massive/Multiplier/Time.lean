import Curvature.Optical.Massive.Multiplier.Family

/-!
# Multiplication of measurable families with prescribed classes

For `st:ff110-1:multiplier` keep the prescribed input class even
at exceptional times in the uniform mode. The same spatial bound
holds on every class. In the bulk mode a change of joint version
leaves the slices and each of their blocks equal almost everywhere.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff H hSize project kernelConstant realProject)
open Sobolev (L2Class Gradient HasWeakGradient Complexified embedL2)
open Sobolev.Complexified (embed)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)

variable {s : ℝ} {q : Mode} {E : Type*} [NormedAddCommGroup E]
    {f f' : Time s × X → E} {u u' : Time s → L2Class 2 E}

namespace Admissible

theorem block_congr {F : Type*} (h : Admissible q f u) (h' : Admissible q f' u')
    (he : f =ᵐ[(intervalMeasure s).prod volume] f') (A : ℕ → L2Class 2 E → F) :
    ∀ᵐ t ∂intervalMeasure s, ∀ j, A j (u t) = A j (u' t) :=
  (h.congr_ae h' he).mono fun _ ht j => congrArg (A j) ht

theorem real_measurable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Admissible q f u) (C : Cutoff) :
    StronglyMeasurable[completed s] u ∧
      ∀ j, StronglyMeasurable[completed s] fun t => realProject C j (u t) :=
  ⟨h.stronglyMeasurable,h.real_project C⟩

theorem complex_measurable [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
    (h : Admissible q f u) (C : Cutoff) :
    StronglyMeasurable[completed s] u ∧
      ∀ j, StronglyMeasurable[completed s] fun t => project C j (u t) :=
  ⟨h.stronglyMeasurable,h.complex_project C⟩

end Admissible

namespace Multiplier

def amplitude {𝕜 : Type*} [NormedAddCommGroup 𝕜] (m : Time s × X → 𝕜)
    (g : Time s → X → Gradient 2 𝕜) :=
  ⨆ t, size (fun x => m (t,x)) (g t)

theorem slice_bound {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] {m : Time s × X → 𝕜}
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume) (g : Time s → X → Gradient 2 𝕜)
    (t : Time s) {v w : L2Class 2 E} (he : ⇑w =ᵐ[volume] fun x => m (t,x) • v x) :
    ‖w‖ₑ ≤ amplitude m g * ‖v‖ₑ := by
  rw [Lp.enorm_def,Lp.enorm_def,eLpNorm_congr_ae he]
  exact (eLpNorm_smul_le_mul_eLpNorm (Lp.memLp v).1 (hm t).1).trans
    (mul_le_mul_left ((le_self_add (a := eLpNorm (fun x => m (t,x)) ⊤ volume)
      (b := eLpNorm (g t) 2 volume)).trans (le_iSup (fun t => size (fun x => m (t,x)) (g t)) t)) _)

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : Time s × X → ℂ} {g : Time s → X → Gradient 2 ℂ}
local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

theorem complex_time (C : Cutoff)
    (hmj : AEStronglyMeasurable m ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (g t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => m (t,x)) (g t)) (hu : Admissible q f u) :
    ∃ v : Time s → L2Class 2 E,
      Admissible q (fun z => m z • f z) v ∧
      (∀ t, ⇑(v t) =ᵐ[volume] fun x => m (t,x) • u t x) ∧
      (∀ t, ‖v t‖ₑ ≤ amplitude m g * ‖u t‖ₑ) ∧
      complexX C q v ≤ ENNReal.ofReal cost * amplitude m g * complexX C q u :=
  ⟨_,hu.multiply_complex hmj hm,fun t => complexOp_ae (hm t) (u t),
    fun t => slice_bound hm g t (complexOp_ae _ _),
    family_complex C hm hg hw (fun t => le_iSup (fun t => size (fun x => m (t,x)) (g t)) t) hu⟩

theorem real_complex_time (C : Cutoff)
    {r : Time s × X → ℝ} {b : Time s → X → Gradient 2 ℝ}
    (hmj : AEStronglyMeasurable r ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => r (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (b t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => r (t,x)) (b t)) (hu : Admissible q f u) :
    ∃ v : Time s → L2Class 2 E,
      Admissible q (fun z => (r z : ℂ) • f z) v ∧
      (∀ t, ⇑(v t) =ᵐ[volume] fun x => (r (t,x) : ℂ) • u t x) ∧
      (∀ t, ‖v t‖ₑ ≤ amplitude r b * ‖u t‖ₑ) ∧
      complexX C q v ≤ ENNReal.ofReal cost * amplitude r b * complexX C q u := by
  have he : amplitude (fun z => (r z : ℂ)) (fun t => promote (b t)) = amplitude r b :=
    iSup_congr fun t => promote_size _ _
  rw [← he]
  exact complex_time C (Complex.continuous_ofReal.comp_aestronglyMeasurable hmj)
    (fun t => promote_mem (hm t)) (fun t => promote_gradient (hg t))
    (fun t => promote_weak (hw t)) hu

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : Time s × X → ℝ} {g : Time s → X → Gradient 2 ℝ}

theorem real_time (C : Cutoff)
    (hmj : AEStronglyMeasurable m ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (g t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => m (t,x)) (g t)) (hu : Admissible q f u) :
    ∃ v : Time s → L2Class 2 E,
      Admissible q (fun z => m z • f z) v ∧
      (∀ t, ⇑(v t) =ᵐ[volume] fun x => m (t,x) • u t x) ∧
      (∀ t, ‖v t‖ₑ ≤ amplitude m g * ‖u t‖ₑ) ∧
      realX C q v ≤ ENNReal.ofReal cost * amplitude m g * realX C q u :=
  ⟨_,hu.multiply_real hmj hm,fun t => Sharp.Frame.multiply_ae (hm t) (u t),
    fun t => slice_bound hm g t (Sharp.Frame.multiply_ae _ _),
    family_real C hm hg hw (fun t => le_iSup (fun t => size (fun x => m (t,x)) (g t)) t) hu⟩

theorem mixed_time (C : Cutoff)
    {r : Time s × X → ℂ} {b : Time s → X → Gradient 2 ℂ}
    (hmj : AEStronglyMeasurable r ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => r (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (b t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => r (t,x)) (b t)) (hu : Admissible q f u) :
    ∃ v : Time s → L2Class 2 (Complexified E),
      Admissible q (fun z => r z • embed (f z)) v ∧
      (∀ t, ⇑(v t) =ᵐ[volume] fun x => r (t,x) • embed (u t x)) ∧
      (∀ t, ‖v t‖ₑ ≤ amplitude r b * ‖u t‖ₑ) ∧
      complexX C q v ≤ ENNReal.ofReal cost * amplitude r b * realX C q u := by
  obtain ⟨v,hv,he,hn,hh⟩ := complex_time C hmj hm hg hw hu.embed_real
  rw [embed_X] at hh
  refine ⟨v,hv,fun t => ?_,fun t => ?_,hh⟩
  · filter_upwards [he t,Sobolev.embedL2_ae (u t)] with x hx hx'
    rw [hx,hx']
  · simpa only [← ofReal_norm,Sobolev.norm_embedL2] using hn t

end Real
end Multiplier
end Curvature.Optical.Massive
