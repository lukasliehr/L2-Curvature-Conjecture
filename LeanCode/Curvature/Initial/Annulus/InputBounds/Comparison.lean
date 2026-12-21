import Curvature.Initial.Annulus.InputBounds.Basic
import Curvature.Parabolic.GraphSetting.Coordinates

/-!
# Positivity and the two closed plateaus

For Definition 43.5 (`st:fm054-1:cutoff-input`), use the order-zero
shell estimate only on the closed transition region. The physical
metric comparison controls the inner region without any smallness
requirement on its derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.CutoffInput

open Extension.Classical (X Sym eSym Choices Setup Matrix3 matrixField metricTrace project
  entries entries_e shellTransition Elliptic)
open Atoms.NormalizedWeights (scaleH scaleK)

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

private theorem norm_scaled (x : X) : ‖(4:ℝ) • x‖ = 4 * ‖x‖ := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]

theorem inner {x : X} (hx : ‖x‖ ≤ 3/4) : D.g x = D.h x ∧ D.k x = D.l x := by
  have he : ξ p x = 1 := p.cut.inner _ (by rw [norm_scaled]; linarith)
  have hg : D.g x = D.h x := by rw [g,he,one_smul]; abel
  have ht := D.trace_physical x
  unfold metricTrace at ht
  exact ⟨hg,by rw [k,hg,he,one_smul,project,ht,mul_zero,zero_smul,sub_zero]⟩

theorem outer {x : X} (hx : 1 ≤ ‖x‖) : D.g x = 1 ∧ D.k x = 0 := by
  have he : ξ p x = 0 := p.cut.outer _ (by rw [norm_scaled]; linarith)
  simp [g,k,he,project]

def perturbation (x : X) : Sym := ξ p x • (scaleH D.w.g x - eSym)

def metricArray (x : X) : Sym := eSym + D.perturbation x

theorem g_eq : D.g = matrixField D.metricArray := by
  funext x
  change 1 + ξ p x • (entries (scaleH D.w.g x).val - 1) =
    entries (Extension.Classical.e + ξ p x • ((scaleH D.w.g x).val - Extension.Classical.e))
  rw [map_add,map_smul,map_sub,entries_e]

theorem annular {x : X} (hx : 3/4 ≤ ‖x‖) (hx' : ‖x‖ ≤ 1) :
    ‖D.w.g ((4:ℝ) • x) - eSym‖ ≤ p.W.Cm 0 * D.d.η.toReal := by
  have hm : (4:ℝ) • x ∈ shellTransition := by
    unfold shellTransition
    simp only [mem_setOf_eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    constructor <;> linarith
  have hb := (norm_le_cNorm hm 0 (fun y => D.w.g y - eSym)).trans
    (le_self_add.trans (D.bounds.annulus 0))
  rw [← ofReal_norm] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (p.W.annular_pos _).le
    ENNReal.toReal_nonneg)).mp hb

theorem small_annular {x : X} (hx : 3/4 ≤ ‖x‖) (hx' : ‖x‖ ≤ 1) :
    ‖D.perturbation x‖ ≤ 1/2 := by
  rw [perturbation,norm_smul]
  exact (mul_le_mul (p.cut.pointwise 0 _) (D.annular hx hx') (norm_nonneg _)
    (zero_le_one.trans p.cut.one_le)).trans D.small_product

theorem small_matrix {x : X} (hx : 3/4 ≤ ‖x‖) (hx' : ‖x‖ ≤ 1) : ‖D.g x - 1‖ ≤ 1/2 := by
  have he : D.g x - 1 = entries (D.perturbation x).val := by
    rw [D.g_eq]
    change entries (Extension.Classical.e + (D.perturbation x).val) - 1 = _
    rw [map_add,entries_e,add_sub_cancel_left]
  rw [he]
  have hn : ‖entries (D.perturbation x).val‖ = ‖(D.perturbation x).val‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [frobenius_norm_sq,Extension.Classical.matrix_length_sq]
  exact hn.trans_le (D.small_annular hx hx')

theorem elliptic : Elliptic D.metricArray := by
  intro x v
  by_cases hx : ‖x‖ ≤ 3/4
  · rw [← D.g_eq,(D.inner hx).1,D.h_eq]
    exact D.physical.elliptic x v
  have hs : ‖D.perturbation x‖ ≤ 1/2 := by
    rcases le_total ‖x‖ 1 with hh|hh
    · exact D.small_annular (not_le.mp hx).le hh
    · have he : ξ p x = 0 := p.cut.outer _ (by rw [norm_scaled]; linarith)
      rw [perturbation,he,zero_smul,norm_zero]
      norm_num
  exact Extension.Classical.elliptic_of_small (q := fun _ => D.perturbation x) (fun _ => hs) x v

theorem positive (x : X) : (D.g x).PosDef := by
  rw [D.g_eq]
  exact D.elliptic.positive x (mem_univ _)

theorem comparison (x v : X) :
    (1/2:ℝ) * ‖v‖^2 ≤ RicciCoordinates.form (D.g x) v v ∧
    RicciCoordinates.form (D.g x) v v ≤ (3/2:ℝ) * ‖v‖^2 := by
  rw [Parabolic.Graph.form_dot,D.g_eq]
  exact D.elliptic x v

end Curvature.Initial.Annulus.CutoffInput
