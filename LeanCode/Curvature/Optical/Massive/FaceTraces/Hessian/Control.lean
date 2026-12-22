import Curvature.Optical.Massive.FaceTraces.Hessian

/-!
# Time L² estimates at one common scale

Keep the same size on the right throughout the construction of the
modified input, its gradient, and the corrected gradient. Only
constant matrices act on the order-one spaces.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sobolev (Hs)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

variable {s : ℝ} {Y : Type*} [NormedAddCommGroup Y]

structure Control (u : Time s → Y) (R : ℝ≥0∞) (A : ℝ) : Prop where
  mem : MemLp u 2 (intervalMeasure s)
  nonneg : 0 ≤ A
  bound : eLpNorm u 2 (intervalMeasure s) ≤ ENNReal.ofReal A * R

namespace Control

variable {u v : Time s → Y} {R : ℝ≥0∞} {A B : ℝ}

theorem sum (hu : Control u R A) (hv : Control v R B) :
    eLpNorm u 2 (intervalMeasure s) + eLpNorm v 2 (intervalMeasure s) ≤
      ENNReal.ofReal (A + B) * R := by
  rw [ENNReal.ofReal_add hu.nonneg hv.nonneg,add_mul]
  exact add_le_add hu.bound hv.bound

theorem add (hu : Control u R A) (hv : Control v R B) : Control (u+v) R (A+B) :=
  ⟨hu.mem.add hv.mem,add_nonneg hu.nonneg hv.nonneg,
    (eLpNorm_add_le hu.mem.1 hv.mem.1 (by norm_num)).trans (hu.sum hv)⟩

theorem sub (hu : Control u R A) (hv : Control v R B) : Control (u-v) R (A+B) :=
  ⟨hu.mem.sub hv.mem,add_nonneg hu.nonneg hv.nonneg,
    (eLpNorm_sub_le hu.mem.1 hv.mem.1 (by norm_num)).trans (hu.sum hv)⟩

theorem matrix {W F : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {w : Time s → Hs 1 2 W}
    (hw : Control w R A) (T : W →L[ℂ] F) (ht : ‖T‖ ≤ B) :
    Control (fun t => Flat.matrix 1 T (w t)) R (B*A) := by
  have hb := (norm_nonneg _).trans ht
  have he : ∀ᵐ t ∂intervalMeasure s, ‖Flat.matrix 1 T (w t)‖ ≤ B * ‖w t‖ :=
    .of_forall fun t => (Flat.matrix_bound T _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  refine ⟨hw.mem.of_le_mul ((Flat.matrix 1 T).continuous.comp_aestronglyMeasurable hw.mem.1) he,
    mul_nonneg hb hw.nonneg,?_⟩
  rw [ENNReal.ofReal_mul hb,mul_assoc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans (mul_le_mul_right hw.bound _)

theorem four {v w w' : Time s → Y} {C D : ℝ}
    (hu : Control u R A) (hv : Control v R B) (hw : Control w R C) (hw' : Control w' R D) :
    eLpNorm u 2 (intervalMeasure s) + eLpNorm v 2 (intervalMeasure s) +
        eLpNorm w 2 (intervalMeasure s) + eLpNorm w' 2 (intervalMeasure s) ≤
      ENNReal.ofReal (A + B + C + D) * R := by
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hu.nonneg hv.nonneg) hw.nonneg) hw'.nonneg,
    ENNReal.ofReal_add (add_nonneg hu.nonneg hv.nonneg) hw.nonneg,add_mul,add_mul]
  exact add_le_add (add_le_add (hu.sum hv) hw.bound) hw'.bound

end Control

end Curvature.Optical.Massive.FaceTraces
