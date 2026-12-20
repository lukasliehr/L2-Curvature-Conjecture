import Curvature.Elliptic.Space.Cutoff

/-!
# Compact truncation in the two derivative norms

The ordered Hessian is obtained by the weak product rule twice. Convergence
of the mixed term follows from the same annular estimate applied to the
entire gradient. The pure cutoff term uses its exact L³ scaling.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Elliptic.Truncation

open Sobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Field V} {G : Field (Form V)} {H : Field (Hessian V)} {R : ℝ}

def extra (R : ℝ) (f : Field V) (G : Field (Form V)) (x : Point) : Hessian V :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
    dCut R j x • G x i + ddCut R i j x • f x

def truncHessian (R : ℝ) (f : Field V) (G : Field (Form V)) (H : Field (Hessian V)) :=
  truncGradient R G H + extra R f G

theorem hessian_formula (R : ℝ) (f : Field V) (G : Field (Form V)) (H : Field (Hessian V))
    (x : Point) (i j : Index) :
    truncHessian R f G H x i j =
      (cutoffR R x • H x i j + dCut R i x • G x j) +
      (dCut R j x • G x i + ddCut R i j x • f x) := rfl

theorem extra_mem (hR : 0 < R) (hf : MemLp f 6) (hg : MemLp G 6) :
    MemLp (extra R f G) 2 := by
  apply memLp_piLp_iff.mpr
  intro i
  apply memLp_piLp_iff.mpr
  intro j
  exact (memLp_compact_mul (Or.inl (hg.eval_piLp i))
    (dCut_smooth R j).continuous (dCut_compact hR j)).add
    (memLp_compact_mul (Or.inl hf) (ddCut_continuous R i j) (ddCut_compact hR i j))

theorem hessian_mem (hR : 0 < R) (hf : MemLp f 6) (hg : MemLp G 6) (hh : MemLp H 2) :
    MemLp (truncHessian R f G H) 2 :=
  (truncGradient_memLp hR (Or.inl hg) hh).add (extra_mem hR hf hg)

theorem hessian_weak [CompleteSpace V] (hR : 0 < R) (hf : MemLp f 6)
    (hg : MemLp G 2) (hg' : MemLp G 6) (hh : MemLp H 2)
    (hw : WeakGradient ⊤ f G) (hw' : WeakGradient ⊤ G H) :
    WeakGradient ⊤ (truncGradient R f G) (truncHessian R f G H) := by
  have ht := hasWeakGradient_truncation hw R
  have hi := (truncGradient_memLp hR (Or.inl hf) hg).locallyIntegrable (by norm_num)
  have hi' := (hessian_mem hR hf hg' hh).locallyIntegrable (by norm_num)
  apply (weak_hessian_eq ht (hi.locallyIntegrableOn _) (hi'.locallyIntegrableOn _)).mp
  apply (weak_hessian_iff ht).mpr
  intro i j
  have h₁ := ((hw'.2 i).postcomp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Index ↦ V) j)).mul_cutoff
    (cutoffR_smooth R).contDiffOn
  have h₂ := (hw.2 i).mul_cutoff (dCut_smooth R j).contDiffOn
  exact h₁.add h₂

def radius (n : ℕ) := (n : ℝ) + 1

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_tendsto : Tendsto radius atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem extra_limit (hf : MemLp f 6) (hg : MemLp G 6) :
    Tendsto (fun n ↦ eLpNorm (extra (radius n) f G) 2 volume) atTop (𝓝 0) := by
  have hm (n) := extra_mem (radius_pos n) hf hg
  apply Extension.Ball.Density.tendsto_gradient_of_entries (by norm_num)
    (fun n i ↦ ((hm n).eval_piLp i).1)
  intro i
  apply Extension.Ball.Density.tendsto_gradient_of_entries (by norm_num)
    (fun n j ↦ (((hm n).eval_piLp i).eval_piLp j).1)
  intro j
  have ht := ((cutoffError_tendsto hg).add (ddCut_product_limit hf i j)).comp radius_tendsto
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) ?_
  intro n
  let r := radius n
  have h₁ := memLp_compact_mul (Or.inl (hg.eval_piLp i))
    (dCut_smooth r j).continuous (dCut_compact (radius_pos n) j)
  have h₂ := memLp_compact_mul (Or.inl hf)
    (ddCut_continuous r i j) (ddCut_compact (radius_pos n) i j)
  apply (eLpNorm_add_le h₁.1 h₂.1 (by norm_num : 1 ≤ (2 : ℝ≥0∞))).trans
  apply add_le_add_left
  exact eLpNorm_mono fun x ↦ (PiLp.norm_apply_le (cutoffError r G x j) i).trans
    (PiLp.norm_apply_le (cutoffError r G x) j)

theorem hessian_limit (hf : MemLp f 6) (hg : MemLp G 6) (hh : MemLp H 2) :
    Tendsto (fun n ↦ eLpNorm (truncHessian (radius n) f G H - H) 2 volume) atTop (𝓝 0) := by
  have ht := ((truncGradient_tendsto (Or.inl hg) hh).comp radius_tendsto).add (extra_limit hf hg)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) ?_
  intro n
  dsimp only [truncHessian,Function.comp_apply]
  rw [add_sub_right_comm]
  exact eLpNorm_add_le (((truncGradient_memLp (radius_pos n) (Or.inl hg) hh).1).sub hh.1)
    (extra_mem (radius_pos n) hf hg).1 (by norm_num)

end Curvature.Elliptic.Truncation
