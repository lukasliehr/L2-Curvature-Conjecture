import Curvature.Optical.Massive.Arrays.Time.Complex
import Curvature.Optical.Massive.Multiplier.Family

/-!
# Time-dependent list estimates

For `st:ff110-1:arrays` the real multiplier acts before time summation.
Then the same constant real-linear map acts on all spatial blocks.
All norms are extended, including the zero-map or zero-multiplier
case when the input sum is infinite. The represented output and
its strongly measurable blocks refer to the same spatial classes.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff realProject project)
open Sobolev (L2Class Gradient HasWeakGradient)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)

variable {s : ℝ} {M : ℝ≥0∞}
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {f : Time s × X → V} {u : Time s → L2Class 2 V}
    {m : Time s × X → ℝ} {g : Time s → X → Gradient 2 ℝ}

section Real
variable [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]

theorem Admissible.map {q : Mode} (D : V →L[ℝ] W) (h : Admissible q f u) :
    Admissible q (D ∘ f) (fun t => D.compLpL 2 volume (u t)) := by
  have he (t : Time s) (ht : ⇑(u t) =ᵐ[volume] fun x => f (t,x)) :
      ⇑(D.compLpL 2 volume (u t)) =ᵐ[volume] fun x => D (f (t,x)) :=
    (D.coeFn_compLpL (u t)).trans (ht.fun_comp D)
  exact ⟨D.continuous.comp_aestronglyMeasurable h.joint,fun hq => (h.two hq).mono he,
    fun hq t => he _ (h.sup hq t)⟩

namespace Arrays
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (C : Cutoff) (D : V →L[ℝ] W)

theorem realX_map (u : Time s → L2Class 2 V) :
    realX C .two (fun t => D.compLpL 2 volume (u t)) ≤ ‖D‖ₑ * realX C .two u := by
  rw [realX,realX,Z,Z,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [T_two,T_two,eLpNorm_enorm,eLpNorm_enorm,← ofReal_norm]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (.of_forall fun t => project_map_norm C D j (u t)) 2

def mapped (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (u : Time s → L2Class 2 V) (t : Time s) : L2Class 2 W :=
  D.compLpL 2 volume (Sharp.Frame.multiply (hm t) (u t))

theorem bulk_map (hmj : AEStronglyMeasurable m ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (g t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => m (t,x)) (g t))
    (hM : ∀ t, Multiplier.size (fun x => m (t,x)) (g t) ≤ M)
    (hu : Admissible .two f u) :
    Admissible .two (fun z => D (m z • f z)) (mapped D hm u) ∧
    (∀ j, StronglyMeasurable[completed s] (fun t => realProject C j (mapped D hm u t))) ∧
    realX C .two (mapped D hm u) ≤
      ENNReal.ofReal Multiplier.cost * ‖D‖ₑ * M * realX C .two u := by
  have h := (hu.multiply_real hmj hm).map D
  refine ⟨h,h.real_project C,?_⟩
  refine (realX_map C D (fun t => Sharp.Frame.multiply (hm t) (u t))).trans ?_
  exact (mul_le_mul_right (Multiplier.family_real C hm hg hw hM hu) ‖D‖ₑ).trans_eq (by ac_rfl)

end Arrays
end Real

namespace Arrays

attribute [local instance] InnerProductSpace.complexToReal

theorem complex_bulk_map [InnerProductSpace ℂ V] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [CompleteSpace V] [CompleteSpace W]
    (C : Cutoff) (D : V →L[ℝ] W)
    (hmj : AEStronglyMeasurable m ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (g t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => m (t,x)) (g t))
    (hM : ∀ t, Multiplier.size (fun x => m (t,x)) (g t) ≤ M)
    (hu : Admissible .two f u) :
    Admissible .two (fun z => D (m z • f z)) (mapped D hm u) ∧
    (∀ j, StronglyMeasurable[completed s] (fun t => project C j (mapped D hm u t))) ∧
    complexX C .two (mapped D hm u) ≤
      ENNReal.ofReal Multiplier.cost * ‖D‖ₑ * M * complexX C .two u := by
  obtain ⟨h,_,hb⟩ := bulk_map C D hmj hm hg hw hM hu
  rw [complexX_eq_realX,complexX_eq_realX]
  exact ⟨h,h.complex_project C,hb⟩

end Arrays
end Curvature.Optical.Massive
