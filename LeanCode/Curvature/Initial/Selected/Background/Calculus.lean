import Curvature.Optical.Partition
import Curvature.Analysis.MatrixEstimates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Chain and product rules for selected phase profiles

Items (2) and (3) of `st:initial-bounds:selected-phase:background`.
Both evaluation vectors are arbitrary. In particular the second
derivative identity allows two distinct labels with equal vectors.
-/

open Filter Set
open scoped ContDiff Matrix.Norms.Frobenius Topology
noncomputable section

namespace Curvature.Initial.Selected.Background

theorem matrix_bounds {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    ‖euclideanOperator B‖ ≤ ‖B‖ := opNorm_le_frobenius B

theorem elementary {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.log (1/x) x ∧ HasDerivAt (fun y : ℝ => y⁻¹) (-1/x^2) x := by
  simp only [neg_div,one_div]
  exact ⟨Real.hasDerivAt_log hx.ne',hasDerivAt_inv hx.ne'⟩

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {W : Set F} {Z : E → F} {P : F → G} {x : E}

theorem scalar_vector {c : E → ℝ} (hc : DifferentiableAt ℝ c x)
    (hz : DifferentiableAt ℝ Z x) (v : E) :
    fderiv ℝ (fun y => c y • Z y) x v =
      c x • fderiv ℝ Z x v + fderiv ℝ c x v • Z x :=
  DFunLike.congr_fun (hc.hasFDerivAt.smul hz.hasFDerivAt).fderiv v

theorem scalar_product {c d : E → ℝ} (hc : DifferentiableAt ℝ c x)
    (hd : DifferentiableAt ℝ d x) (v : E) :
    fderiv ℝ (fun y => c y * d y) x v =
      c x * fderiv ℝ d x v + fderiv ℝ c x v * d x := scalar_vector hc hd v

theorem contraction {ι : Type*} (I : Finset ι) {c d : ι → E → ℝ}
    (hc : ∀ i ∈ I, DifferentiableAt ℝ (c i) x) (hd : ∀ i ∈ I, DifferentiableAt ℝ (d i) x)
    (v : E) :
    fderiv ℝ (fun y => ∑ i ∈ I, c i y * d i y) x v =
      ∑ i ∈ I, (c i x * fderiv ℝ (d i) x v + fderiv ℝ (c i) x v * d i x) := by
  have hh (i) (hi : i ∈ I) : DifferentiableAt ℝ (fun y => c i y * d i y) x :=
    (hc i hi).mul (hd i hi)
  rw [fderiv_fun_sum hh,_root_.sum_apply]
  exact Finset.sum_congr rfl fun i hi => scalar_product (hc i hi) (hd i hi) _

theorem chain_first (ho : IsOpen U) (hw : IsOpen W)
    (hz : ContDiffOn ℝ ∞ Z U) (hp : ContDiffOn ℝ ∞ P W)
    (hm : MapsTo Z U W) (hx : x ∈ U) (v : E) :
    fderiv ℝ (P ∘ Z) x v = fderiv ℝ P (Z x) (fderiv ℝ Z x v) :=
  DFunLike.congr_fun (fderiv_comp x
    ((hp.contDiffAt (hw.mem_nhds (hm hx))).differentiableAt (by simp))
    ((hz.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))) v

theorem chain_second (ho : IsOpen U) (hw : IsOpen W)
    (hz : ContDiffOn ℝ ∞ Z U) (hp : ContDiffOn ℝ ∞ P W)
    (hm : MapsTo Z U W) (hx : x ∈ U) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (P ∘ Z) y v) x w =
      fderiv ℝ P (Z x) (fderiv ℝ (fun y => fderiv ℝ Z y v) x w) +
      fderiv ℝ (fderiv ℝ P) (Z x) (fderiv ℝ Z x w) (fderiv ℝ Z x v) := by
  have he : (fun y => fderiv ℝ (P ∘ Z) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ P (Z y) (fderiv ℝ Z y v) :=
    (ho.eventually_mem hx).mono fun _ hy => chain_first ho hw hz hp hm hy v
  have hz' := hz.contDiffAt (ho.mem_nhds hx)
  have hp' := hp.contDiffAt (hw.mem_nhds (hm hx))
  have hd := hz'.differentiableAt (by simp)
  have hpD := (hp'.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp)
  have hd₁ : DifferentiableAt ℝ (fun y => fderiv ℝ P (Z y)) x := hpD.comp x hd
  have hd₂ := ((hz'.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt
    (by simp)).clm_apply (differentiableAt_const v)
  rw [he.fderiv_eq,fderiv_clm_apply hd₁ hd₂,fderiv_fun_comp x hpD hd]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]

theorem commute (ho : IsOpen U) (hz : ContDiffOn ℝ ∞ Z U)
    (hx : x ∈ U) {l r : List E} (hp : l.Perm r) :
    Sobolev.directional l Z x = Sobolev.directional r Z x :=
  Sobolev.directional_perm ho
    (hz.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) le_rfl hp hx

end Curvature.Initial.Selected.Background
