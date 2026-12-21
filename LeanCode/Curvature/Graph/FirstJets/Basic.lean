import Curvature.Graph.ExactH.Jet
import Curvature.Einstein.NormalFlow.Field

/-!
# First-jet variables in the graph formula

For `st:fd030-3:coefficients`, use the wave metric, the spatial
derivative of its coordinate flow and the slope in the original
spatial labels. The projection is the one in `st:graph-a:exact-H`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Graph.FirstJets
open Sobolev (axis)
open Einstein (point spacetime spacePart Sym Mat admissible)
open RicciCoordinates (form)

abbrev Jet := Sym 4 × (X →L[ℝ] X) × Slope

def V (M : Sym 4) := Einstein.NormalFlow.V (fun _ => M) 0

def U (M : Sym 4) := spacePart (V M)

def E (c : Jet) (i : Fin 3) : Einstein.X :=
  point 0 (c.2.1 (axis i)) + c.2.2 (axis i) • V c.1

def gram (c : Jet) : Mat 3 :=
  Matrix.of fun i j => form c.1.val (E c i) (E c j)

def W (c : Jet) :=
  V c.1 - ∑ i, ∑ j, ((gram c)⁻¹ i j * form c.1.val (E c j) (V c.1)) • E c i

def denom (c : Jet) := -form c.1.val (W c) (W c)

def N (c : Jet) := (√(denom c))⁻¹ • W c

def A₀ (C a : ℝ) := C * Real.exp (C*a)
def Ch (C a : ℝ) := C * √(A₀ C a)
def slope (C a : ℝ) := (2 * Ch C a)⁻¹
def gramBound (C a : ℝ) := 4*A₀ C a/3

theorem V_entry (M : Sym 4) (i : Fin 4) :
    V M i = M.val⁻¹ i 0 / M.val⁻¹ 0 0 :=
  Einstein.NormalFlow.V_entry (fun _ => M) 0 i

theorem U_entry (M : Sym 4) (i : Fin 3) :
    U M i = M.val⁻¹ i.succ 0 / M.val⁻¹ 0 0 := V_entry _ _

theorem V_time {M : Sym 4} (hm : M ∈ admissible) : V M 0 = 1 := by
  rw [V_entry,div_self hm.2.1.ne]

theorem V_eq {M : Sym 4} (hm : M ∈ admissible) : V M = point 1 (U M) := by
  rw [U,← V_time hm,Einstein.point_spacePart]

theorem velocity_smooth : ContDiffOn ℝ ∞ V admissible := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  simp_rw [V_entry]
  exact ((Einstein.inverse_entry_smooth i 0).mono Einstein.admissible_regular).div
    ((Einstein.inverse_entry_smooth 0 0).mono Einstein.admissible_regular) (fun _ h => h.2.1.ne)

theorem U_smooth : ContDiffOn ℝ ∞ U admissible :=
  Einstein.CanonicalData.spatialOut.contDiff.comp_contDiffOn velocity_smooth

theorem gram_symm (c : Jet) : (gram c).IsSymm :=
  Matrix.IsSymm.ext fun i j => RicciCoordinates.form_symm (Einstein.symm c.1) (E c j) (E c i)

theorem A₀_pos {C : ℝ} (hC : 1 ≤ C) (a : ℝ) : 0 < A₀ C a :=
  mul_pos (zero_lt_one.trans_le hC) (Real.exp_pos _)

theorem Ch_pos {C : ℝ} (hC : 1 ≤ C) (a : ℝ) : 0 < Ch C a :=
  mul_pos (zero_lt_one.trans_le hC) (Real.sqrt_pos.mpr (A₀_pos hC a))

theorem slope_pos {C : ℝ} (hC : 1 ≤ C) (a : ℝ) : 0 < slope C a :=
  inv_pos.mpr (mul_pos (by norm_num) (Ch_pos hC a))

theorem slope_eq {C : ℝ} (hC : 1 ≤ C) (a : ℝ) :
    slope C a = (2 * C ^ (3/2:ℝ) * Real.exp (C*a/2))⁻¹ := by
  have hc := zero_lt_one.trans_le hC
  have hb : C ^ (3/2:ℝ) = C * √C := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hc,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [slope,Ch,A₀,Real.sqrt_mul hc.le,← Real.exp_half,hb]
  congr 1
  ring

theorem gramBound_pos {C : ℝ} (hC : 1 ≤ C) (a : ℝ) : 0 < gramBound C a :=
  div_pos (mul_pos (by norm_num) (A₀_pos hC a)) (by norm_num)

end Curvature.Graph.FirstJets
