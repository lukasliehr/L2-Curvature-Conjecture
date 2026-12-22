import Curvature.Optical.Massive.Multiplier.Measurable
import Curvature.Optical.Massive.Multiplier.Real

/-!
# Multiplication before the time sum

For `st:ff110-1:multiplier` the pointwise block inequalities
hold on the chosen spatial classes. Sum the nonnegative matrix
columns before estimating the input norm. No choice of a
measurable family of weak gradients is needed.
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

variable {s : ℝ} {q : Mode} {M : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E]
    {f : Time s × X → E} {u : Time s → L2Class 2 E}

namespace Multiplier

theorem sum_bounds {a b : ℕ → Time s → ℝ≥0∞}
    (hb : ∀ j, Measurable[completed s,_] (b j))
    (h : ∀ k t, a k t ≤ ENNReal.ofReal (kernelConstant 1 ^ 2) * M *
      ∑' j, decay k j * b j t) :
    Z q a ≤ ENNReal.ofReal cost * M * Z q b := by
  let m (k j : ℕ) := ENNReal.ofReal (kernelConstant 1 ^ 2) * M * decay k j
  have hc (j) : (∑' k, m k j) ≤ ENNReal.ofReal cost * M := by
    unfold m
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (half_column j) _).trans ?_
    rw [mul_right_comm,← ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal column_cost) _
  apply columns q hc hb
  intro k
  have hh (t) : a k t ≤ ∑' j, m k j * b j t := by
    refine (h k t).trans_eq ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => (mul_assoc _ _ _).symm
  cases q with
  | two => exact Eventually.of_forall hh
  | sup => exact hh

end Multiplier

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : Time s × X → ℂ} {g : Time s → X → Gradient 2 ℂ}
local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

omit [FiniteDimensional ℂ E] in
theorem Admissible.multiply_complex (hmj : AEStronglyMeasurable m ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume) (hu : Admissible q f u) :
    Admissible q (fun z => m z • f z) (fun t => Multiplier.complexOp (hm t) (u t)) := by
  have he (t) (ht : ⇑(u t) =ᵐ[volume] fun x => f (t,x)) :
      ⇑(Multiplier.complexOp (hm t) (u t)) =ᵐ[volume] fun x => m (t,x) • f (t,x) := by
    filter_upwards [Multiplier.complexOp_ae (hm t) (u t),ht] with x hx hx'
    rw [hx,hx']
  exact ⟨hmj.smul hu.joint,fun h => (hu.two h).mono he,fun h t => he _ (hu.sup h t)⟩

namespace Multiplier

theorem family_complex (C : Cutoff)
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (g t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => m (t,x)) (g t))
    (hM : ∀ t, size (fun x => m (t,x)) (g t) ≤ M) (hu : Admissible q f u) :
    complexX C q (fun t => complexOp (hm t) (u t)) ≤ ENNReal.ofReal cost * M * complexX C q u := by
  refine sum_bounds (fun j => (hu.complex_project C j).enorm) fun k t => ?_
  exact (blocks_complex C (hm t) (hg t) (hw t) (complexOp_ae (hm t) (u t)) k).trans
    (mul_le_mul_left (mul_le_mul_right (hM t) _) _)

theorem family_real_complex (C : Cutoff)
    {r : Time s × X → ℝ} {b : Time s → X → Gradient 2 ℝ}
    (hm : ∀ t, MemLp (fun x => r (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (b t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => r (t,x)) (b t))
    (hM : ∀ t, size (fun x => r (t,x)) (b t) ≤ M) (hu : Admissible q f u) :
    complexX C q (fun t => complexOp (promote_mem (hm t)) (u t)) ≤
      ENNReal.ofReal cost * M * complexX C q u := by
  refine family_complex C (m := fun z => (r z : ℂ)) (g := fun t => promote (b t))
    (fun t => promote_mem (hm t)) (fun t => promote_gradient (hg t))
    (fun t => promote_weak (hw t)) (fun t => ?_) hu
  exact (promote_size _ _).trans_le (hM t)

end Multiplier
end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : Time s × X → ℝ} {g : Time s → X → Gradient 2 ℝ}

omit [FiniteDimensional ℝ E] in
theorem Admissible.multiply_real (hmj : AEStronglyMeasurable m ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume) (hu : Admissible q f u) :
    Admissible q (fun z => m z • f z) (fun t => Sharp.Frame.multiply (hm t) (u t)) := by
  have he (t) (ht : ⇑(u t) =ᵐ[volume] fun x => f (t,x)) :
      ⇑(Sharp.Frame.multiply (hm t) (u t)) =ᵐ[volume] fun x => m (t,x) • f (t,x) := by
    filter_upwards [Sharp.Frame.multiply_ae (hm t) (u t),ht] with x hx hx'
    rw [hx,hx']
  exact ⟨hmj.smul hu.joint,fun h => (hu.two h).mono he,fun h t => he _ (hu.sup h t)⟩

theorem Admissible.embed_real (hu : Admissible q f u) :
    Admissible q (fun z => embed (f z)) (fun t => embedL2 (u t)) := by
  have he (t) (ht : ⇑(u t) =ᵐ[volume] fun x => f (t,x)) :
      ⇑(embedL2 (u t)) =ᵐ[volume] fun x => embed (f (t,x)) := by
    filter_upwards [Sobolev.embedL2_ae (u t),ht] with x hx hx'
    rw [hx,hx']
  exact ⟨embed.continuous.comp_aestronglyMeasurable hu.joint,fun h => (hu.two h).mono he,
    fun h t => he _ (hu.sup h t)⟩

namespace Multiplier

theorem family_real (C : Cutoff)
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (g t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => m (t,x)) (g t))
    (hM : ∀ t, size (fun x => m (t,x)) (g t) ≤ M) (hu : Admissible q f u) :
    realX C q (fun t => Sharp.Frame.multiply (hm t) (u t)) ≤
      ENNReal.ofReal cost * M * realX C q u := by
  refine sum_bounds (fun j => (hu.real_project C j).enorm) fun k t => ?_
  exact (blocks_real C (hm t) (hg t) (hw t) (Sharp.Frame.multiply_ae (hm t) (u t)) k).trans
    (mul_le_mul_left (mul_le_mul_right (hM t) _) _)

theorem embed_X (C : Cutoff) (q : Mode) (u : Time s → L2Class 2 E) :
    complexX C q (fun t => embedL2 (u t)) = realX C q u := by
  simp only [complexX,realX,embed_block]

theorem family_mixed (C : Cutoff)
    {r : Time s × X → ℂ} {b : Time s → X → Gradient 2 ℂ}
    (hm : ∀ t, MemLp (fun x => r (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (b t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => r (t,x)) (b t))
    (hM : ∀ t, size (fun x => r (t,x)) (b t) ≤ M) (hu : Admissible q f u) :
    complexX C q (fun t => complexOp (hm t) (embedL2 (u t))) ≤
      ENNReal.ofReal cost * M * realX C q u :=
  (family_complex C hm hg hw hM hu.embed_real).trans_eq
    (congrArg (ENNReal.ofReal cost * M * ·) (embed_X C q u))

end Multiplier
end Real
end Curvature.Optical.Massive
