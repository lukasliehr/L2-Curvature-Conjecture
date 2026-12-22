import Curvature.Exterior.GraphJets.Differentiated
import Curvature.Exterior.GraphJets.Levels

/-!
# Keeping the small amplitude in the differentiated source

For `st:fd094-1:graph-jets`, the first coefficient derivative
gains the small amplitude once the Hessian is bounded pointwise.
Higher coefficient derivatives need only the linear growth bound
in the highest derivative, since they multiply derivatives of the
height defect of order at most q.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (SpatialVector Mat)
open Interior (Space O J)
open Extension.Ball.Density (D₂)
open Optical.JetProducts (jet nonneg term)
open Sobolev (axis)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

def sourceCost (q : ℕ) (K B D : ℝ) :=
  D + 3*2^q*(B*(1+3*K) + D*K)

variable {p : Parameters} {η τ M H t K B D : ℝ} {f : Fields} {j q : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}

theorem sourceCost_pos (q : ℕ) (hK : 1 ≤ K) (hB : 0 < B) (hD : 0 < D) :
    0 < sourceCost q K B D := by unfold sourceCost; positivity

variable (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j))

include h ht

theorem source_continuous (σ : Fin q → Fin 3) :
    ContinuousOn (J (A d Y t) 0 (word σ (u d Y t))) (O (radius q)) := by
  have hh := hessian_smooth isOpen_ball (word_smooth isOpen_ball (u_smooth h ht) σ)
  have hc := (contract.continuous.comp_continuousOn (A_smooth h ht).continuousOn).clm_apply
    hh.continuousOn
  exact (hc.mono (outer_subset q)).congr fun z _ => J_contract _ _ z

theorem first_pointwise (hz : z ∈ O (radius 1)) (σ : Fin 1 → Fin 3)
    (ha : ‖(fderiv ℝ (A d Y t) z : Chart.Lin SpatialVector (Mat 3))‖ ≤
      B*(f.amplitude j + ‖D₂ (u d Y t) z‖))
    (hf : ‖fderiv ℝ (forcing d Y t) z‖ ≤ B*f.amplitude j*(1+‖D₂ (u d Y t) z‖)) :
    ‖J (A d Y t) 0 (word σ (u d Y t)) z‖ ≤
      B*f.amplitude j*(1+‖D₂ (u d Y t) z‖) +
        B*(f.amplitude j + ‖D₂ (u d Y t) z‖)*‖D₂ (u d Y t) z‖ := by
  rw [word,List.ofFn_succ,List.ofFn_zero,Function.comp_apply]
  exact (first_source_bound h ht (outer_subset _ hz) (σ 0)).trans
    (add_le_add hf (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))

theorem coefficient_low (hq : 2 ≤ q) (hb : 0 ≤ B)
    (hu : Level q (u d Y t) (f.enlarged η j) K) (hz : z ∈ O (radius q))
    (ha : ‖(fderiv ℝ (A d Y t) z : Chart.Lin SpatialVector (Mat 3))‖ ≤
      B*(f.amplitude j + ‖D₂ (u d Y t) z‖)) :
    ‖(fderiv ℝ (A d Y t) z : Chart.Lin SpatialVector (Mat 3))‖ ≤
      B*(1+3*K)*f.enlarged η j := by
  have he := hessian_operator isOpen_ball (u_smooth h ht) (outer_subset _ hz) 0
  rw [norm_iteratedFDeriv_zero] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left ((term hq).trans (hu.jet_le z hz))
    (by norm_num))
  exact ha.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (sizes h).2.1 hh) hb).trans_eq (by ring))

theorem higher_pointwise (hq : 2 ≤ q) (hB : 0 < B) (hD : 0 < D)
    (hu : Level q (u d Y t) (f.enlarged η j) K) (hz : z ∈ O (radius q))
    (σ : Fin q → Fin 3)
    (ha : ‖(fderiv ℝ (A d Y t) z : Chart.Lin SpatialVector (Mat 3))‖ ≤
      B*(f.amplitude j + ‖D₂ (u d Y t) z‖))
    (hA : jet q (A d Y t) z ≤ D*(1+‖iteratedFDeriv ℝ (q+1) (u d Y t) z‖))
    (hF : jet q (forcing d Y t) z ≤
      D*f.amplitude j*(1+‖iteratedFDeriv ℝ (q+1) (u d Y t) z‖)) :
    ‖J (A d Y t) 0 (word σ (u d Y t)) z‖ ≤
      sourceCost q K B D * f.enlarged η j * (1+‖iteratedFDeriv ℝ (q+1) (u d Y t) z‖) := by
  let T := ‖iteratedFDeriv ℝ (q+1) (u d Y t) z‖
  let b := f.enlarged η j
  have hb : 0 ≤ b := (sizes h).1.trans (sizes h).2.1
  have ht' : 0 ≤ T := norm_nonneg _
  have hf : ‖iteratedFDeriv ℝ q (forcing d Y t) z‖ ≤ D*b*(1+T) :=
    ((term le_rfl).trans hF).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sizes h).2.1 hD.le) (by positivity))
  have hl := coefficient_low h ht hq hB.le hu hz ha
  have hh := mul_le_mul hA (hu.jet_le z hz) nonneg (nonneg.trans hA)
  refine (source_bound h ht (outer_subset _ hz) hq σ).trans ?_
  refine (add_le_add hf (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hl (le_add_of_nonneg_left zero_le_one : T ≤ 1+T)
      ht' ((norm_nonneg _).trans hl)) hh) (by positivity))).trans_eq ?_
  unfold sourceCost b T
  ring

end Curvature.Exterior.GraphJets
