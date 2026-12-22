import Curvature.Optical.Massive.Besov.Estimate
import Curvature.Optical.Massive.Arrays.Complex
import Curvature.Optical.Massive.Blocks.First

/-!
# Included lists of the two massive blocks

For the second block keep all four entries of the trace-free
tensor. The scalar pair in the first block and the covectors in
both blocks have their ordinary entry norms. Split complex entries
into real and imaginary parts before forming X₂.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Besov

open Sharp (X Cutoff)
open Sharp.Frame (Word)
open Sobolev (L2Class Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Split (Target splitPoint)
attribute [local instance] InnerProductSpace.complexToReal

abbrev Lists₁ := WithLp 2 (Target (Fin 2) × Target (Fin 2))
abbrev Lists₂ := WithLp 2 (Target (Word 2) × Target (Fin 2))

def entries₁ : W₁ →ₗᵢ[ℝ] Lists₁ where
  toFun w := WithLp.toLp 2 (splitPoint _ w.ofLp.1,splitPoint _ w.ofLp.2)
  map_add' u v := by
    simp only [WithLp.ofLp_add,Prod.fst_add,Prod.snd_add,map_add,← WithLp.toLp_add,
      Prod.mk_add_mk]
  map_smul' c u := by
    simp only [WithLp.ofLp_smul,Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,
      ← WithLp.toLp_smul,Prod.smul_mk]
  norm_map' w := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (splitPoint _ w.ofLp.1,splitPoint _ w.ofLp.2)‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 w]
    exact congrArg₂ (· + ·) (congrArg (· ^ (2:ℕ)) (Arrays.splitPoint_norm w.ofLp.1))
      (congrArg (· ^ (2:ℕ)) (Arrays.splitPoint_norm w.ofLp.2))

def entries₂ : W₂ →ₗᵢ[ℝ] Lists₂ where
  toFun w := WithLp.toLp 2 (splitPoint _ w.ofLp.1.val,splitPoint _ w.ofLp.2)
  map_add' u v := by
    simp only [WithLp.ofLp_add,Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,
      ← WithLp.toLp_add,Prod.mk_add_mk]
  map_smul' c u := by
    simp only [WithLp.ofLp_smul,Prod.smul_fst,Prod.smul_snd,map_smul,
      RingHom.id_apply,← WithLp.toLp_smul,Prod.smul_mk]
    exact congrArg (fun w => WithLp.toLp 2 (w,c • splitPoint _ u.ofLp.2))
      (map_smul (splitPoint (Word 2)) c u.ofLp.1.val)
  norm_map' w := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (splitPoint _ w.ofLp.1.val,splitPoint _ w.ofLp.2)‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 w]
    exact congrArg₂ (· + ·) (congrArg (· ^ (2:ℕ)) (Arrays.splitPoint_norm w.ofLp.1.val))
      (congrArg (· ^ (2:ℕ)) (Arrays.splitPoint_norm w.ofLp.2))

variable {s C K : ℝ} (χ : Cutoff)
    {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : Time s → L2Class 2 W →L[ℂ] L2Class 2 (Gradient 2 W)}

theorem component_bound (hA : Strong A C) (hK : 0 ≤ K) (hH : ∀ t, Half (A t) K)
    (J : W →ₗᵢ[ℝ] V) (u : Bulk s W) :
    Xq χ .two (gradientInclusion J ∘ op hA u) ≤
      ENNReal.ofReal (total C K) * Xq χ .two (J ∘ u) := by
  have he : (Lp.memLp u).toLp u = u := Lp.ext (Lp.memLp u).coeFn_toLp
  simpa only [he] using included χ hA hK hH J (gradientInclusion J) (Lp.memLp u)

end Curvature.Optical.Massive.Besov
