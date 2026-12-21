import Curvature.Einstein.IterationSetting.Tensor
import Curvature.Einstein.Extrema

/-!
# Uniform coercivity and speed on a coefficient region

The extrema here are taken on the outer member of the pair in
`st:einstein-b:setting`. The least eigenvalue includes the identity row
of the reduced system. It can therefore differ from the least eigenvalue
of the four derivative rows.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Region
open Frozen
open Wave (Eucl)

variable (L : Region) {z : Sym 4}

def timeLower : ℝ := sInf (leastTime '' L.carrier)
def timeUpper : ℝ := sSup (greatestTime '' L.carrier)
def spaceBound (j : Fin 3) : ℝ := sSup ((fun z : Sym 4 => ‖scalarA z.val j‖) '' L.carrier)
def speed : ℝ := max 1 (L.timeLower⁻¹ * ∑ j, L.spaceBound j)

theorem timeEigen_continuous (i : Fin 5) :
    ContinuousOn (fun z => (timeSpectrum z).value i) L.carrier := by
  have hc : ContinuousOn (fun z : Sym 4 => scalarA₀ z.val) L.carrier :=
    scalarA₀_smooth.continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hz => L.unit hz)
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hd,hs⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) ε hε
  refine ⟨δ,hd,fun y hy h => ?_⟩
  have h' := hs hy h
  rw [dist_eq_norm] at h'
  rw [Real.dist_eq]
  exact ((timeSpectrum y).perturbation (timeSpectrum x) i).trans_lt h'

theorem spaceNorm_continuous (j : Fin 3) :
    ContinuousOn (fun z : Sym 4 => ‖scalarA z.val j‖) L.carrier :=
  ((scalarA_smooth j).continuousOn.comp continuous_subtype_val.continuousOn
    (fun _ hz => L.unit hz)).norm

theorem timeLower_attained : ∃ z ∈ L.carrier, leastTime z = L.timeLower :=
  (L.compact.image_of_continuousOn (L.timeEigen_continuous 0)).sInf_mem (L.nonempty.image _)

theorem timeUpper_attained : ∃ z ∈ L.carrier, greatestTime z = L.timeUpper :=
  (L.compact.image_of_continuousOn (L.timeEigen_continuous 4)).sSup_mem (L.nonempty.image _)

theorem spaceBound_attained (j : Fin 3) :
    ∃ z ∈ L.carrier, ‖scalarA z.val j‖ = L.spaceBound j :=
  (L.compact.image_of_continuousOn (L.spaceNorm_continuous j)).sSup_mem (L.nonempty.image _)

theorem timeLower_pos : 0 < L.timeLower := by
  obtain ⟨x,hx,he⟩ := L.timeLower_attained
  exact (leastTime_pos (L.subset hx)).trans_eq he

theorem le_leastTime (hz : z ∈ L.carrier) : L.timeLower ≤ leastTime z :=
  csInf_le (L.compact.image_of_continuousOn (L.timeEigen_continuous 0)).bddBelow
    (mem_image_of_mem _ hz)

theorem greatestTime_le (hz : z ∈ L.carrier) : greatestTime z ≤ L.timeUpper :=
  le_csSup (L.compact.image_of_continuousOn (L.timeEigen_continuous 4)).bddAbove
    (mem_image_of_mem _ hz)

theorem timeLower_le_timeUpper : L.timeLower ≤ L.timeUpper := by
  obtain ⟨x,hx⟩ := L.nonempty
  have h : leastTime x ≤ greatestTime x := (timeSpectrum x).ordered (by decide)
  exact (L.le_leastTime hx).trans (h.trans (L.greatestTime_le hx))

theorem spaceNorm_le (hz : z ∈ L.carrier) (j : Fin 3) : ‖scalarA z.val j‖ ≤ L.spaceBound j :=
  le_csSup (L.compact.image_of_continuousOn (L.spaceNorm_continuous j)).bddAbove
    (mem_image_of_mem _ hz)

theorem time_bounds (hz : z ∈ L.carrier) (q : ℕ) (U : State q) :
    L.timeLower * ‖U‖^2 ≤ ⟪U,A₀ q z.val U⟫ ∧
      ⟪U,A₀ q z.val U⟫ ≤ L.timeUpper * ‖U‖^2 := by
  obtain ⟨hl,hu⟩ := Frozen.time_bounds q z U
  exact ⟨(mul_le_mul_of_nonneg_right (L.le_leastTime hz) (sq_nonneg _)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (L.greatestTime_le hz) (sq_nonneg _))⟩

theorem time_extrema {q : ℕ} (hq : 0 < q) :
    let eig := {a : ℝ | ∃ z ∈ L.carrier, ∃ U : State q, ‖U‖ = 1 ∧ A₀ q z.val U = a • U}
    IsLeast eig L.timeLower ∧ IsGreatest eig L.timeUpper := by
  intro eig
  obtain ⟨x,hx,hex⟩ := L.timeLower_attained
  obtain ⟨y,hy,hey⟩ := L.timeUpper_attained
  refine ⟨⟨⟨x,hx,hex ▸ (extreme_eigenvalues hq x).1.1⟩,?_⟩,
    ⟨⟨y,hy,hey ▸ (extreme_eigenvalues hq y).2.1⟩,?_⟩⟩
  · rintro a ⟨z,hz,h⟩
    exact (L.le_leastTime hz).trans ((extreme_eigenvalues hq z).1.2 h)
  · rintro a ⟨z,hz,h⟩
    exact ((extreme_eigenvalues hq z).2.2 h).trans (L.greatestTime_le hz)

theorem space_extreme {q : ℕ} (hq : 0 < q) (j : Fin 3) :
    IsGreatest ((fun z : Sym 4 => ‖A q z.val j‖) '' L.carrier) (L.spaceBound j) := by
  simp only [A,tensor_norm hq]
  exact ⟨L.spaceBound_attained j,by rintro _ ⟨z,hz,rfl⟩; exact L.spaceNorm_le hz j⟩

theorem one_le_speed : 1 ≤ L.speed := le_max_left _ _

theorem speed_bound (hz : z ∈ L.carrier) (q : ℕ) (w : Eucl 3) (hw : ‖w‖ = 1) (U : State q) :
    |∑ j, w j * ⟪U,A q z.val j U⟫| ≤ L.speed * ⟪U,A₀ q z.val U⟫ := by
  have hl := L.timeLower_pos
  have hv := zero_le_one.trans L.one_le_speed
  calc
    _ ≤ ∑ j, |w j * ⟪U,A q z.val j U⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, L.spaceBound j * ‖U‖^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hw : |w j| ≤ 1 := by
        rw [← hw,← Real.norm_eq_abs]
        exact PiLp.norm_apply_le w j
      have hm : ‖A q z.val j‖ ≤ L.spaceBound j :=
        (tensor_norm_le q _).trans (L.spaceNorm_le hz j)
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hw).trans ?_
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left ((A q z.val j).le_opNorm U) (norm_nonneg _)).trans
          (by rw [← mul_assoc,mul_comm ‖U‖,mul_assoc,← sq]
              exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)))
    _ = (∑ j, L.spaceBound j) * ‖U‖ ^ 2 := (Finset.sum_mul ..).symm
    _ ≤ L.speed * (L.timeLower * ‖U‖ ^ 2) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← div_le_iff₀ hl,div_eq_inv_mul]
      exact le_max_right _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (L.time_bounds hz q U).1 hv

theorem system_bounds (q : ℕ) {f : Wave.Point 3 → Sym 4} {p : Wave.Point 3}
    (hp : f p ∈ L.carrier) :
    (system q (fun x => (f x).val)).CoerciveAt L.timeLower L.timeUpper p ∧
    (system q (fun x => (f x).val)).SpeedAt L.speed p :=
  ⟨L.time_bounds hp q,zero_le_one.trans L.one_le_speed,L.speed_bound hp q⟩

end Curvature.Einstein.Region
