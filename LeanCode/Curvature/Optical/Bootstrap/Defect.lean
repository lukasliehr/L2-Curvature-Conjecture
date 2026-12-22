import Curvature.Optical.Bootstrap.Defect.Geometry
import Curvature.Optical.Bootstrap.Low

/-!
# Gradient decomposition of scalar acceleration

Lemma `st:fd112-2:d-gradient`. The two terms are the time
derivative of κ − ζ and the weighted contraction n χ · (κ − ζ).
All size estimates use these same fields in the given parallel list.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ ListSpace Word)
open Sharp.Euclidean (energy)
open Heat (Profiles)
open Massive (Xq)
open Massive.EnergyProduct (restrict spatialNorm)
open Massive.EnergySpace (smoothCost smoothCost_pos)
open Tensor (oneFormEquiv)

variable {K₀ η s h : ℝ} {p : Profiles} {C : Cutoff}

namespace Defect

abbrev One := ListSpace (0+1)
abbrev Two := ListSpace (0+2)

def row (u : Two) : One →L[ℝ] One :=
  LinearMap.toContinuousLinearMap {
    toFun f := WithLp.toLp 2 fun i => ∑ j, u ![i 0,j] * f ![j]
    map_add' f g := by
      refine PiLp.ext fun i => ?_
      change ∑ j, u ![i 0,j] * (f ![j] + g ![j]) = (_ : ℝ)
      simp only [mul_add,Finset.sum_add_distrib]
      rfl
    map_smul' c f := by
      refine PiLp.ext fun i => ?_
      change ∑ j, u ![i 0,j] * (c * f ![j]) = c * ∑ j, u ![i 0,j] * f ![j]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

def contract : Two →L[ℝ] One →L[ℝ] One :=
  LinearMap.toContinuousLinearMap {
    toFun := row
    map_add' u v := by
      apply ContinuousLinearMap.ext
      intro f
      refine PiLp.ext fun i => ?_
      change ∑ j, (u ![i 0,j] + v ![i 0,j]) * f ![j] = (_ : ℝ)
      simp only [add_mul,Finset.sum_add_distrib]
      rfl
    map_smul' c u := by
      apply ContinuousLinearMap.ext
      intro f
      refine PiLp.ext fun i => ?_
      change ∑ j, c * u ![i 0,j] * f ![j] = c * ∑ j, u ![i 0,j] * f ![j]
      simp only [mul_assoc,Finset.mul_sum] }

theorem contract_apply (u : Two) (f : One) (i : Word 1) :
    contract u f i = ∑ j, u ![i 0,j] * f ![j] := rfl

theorem one (e : Basis₂) (f : Tensor X 0 1) (i : Word 1) :
    Sharp.Frame.components e 0 1 f i = oneFormEquiv X f (e (i 0)) := by
  have he : Fin.append (Fin.elim0 : Word 0) i = i := by
    funext k
    fin_cases k
    rfl
  exact (congrArg (fun w => Sharp.Frame.components e 0 1 f w) he.symm).trans
    ((Sharp.Frame.components_append e 0 1 f Fin.elim0 i).trans (Tensor.oneForm_component _ _ _ _))

def errorCost (K₀ : ℝ) :=
  Massive.Multiplier.cost * SmallFace.coeffBound K₀ *
    Massive.EnergyProduct.flatCost (finrank ℝ Two) (finrank ℝ One) *
    ‖contract‖ * Low.flat K₀ 2 * Low.vCost K₀

def cost (K₀ : ℝ) := smoothCost (traceCost K₀) (0+1) * Low.vCost K₀ + errorCost K₀

end Defect

namespace SmallFace

variable (A : SmallFace C p K₀ h η s)

theorem Pd_smooth : Smooth s A.setting.Pd := by
  intro i j
  simp only [Hodge.Geometry.Pd,Pi.sub_apply,map_sub]
  exact (CutTrace.kappa_smooth A.setting i j).sub (A.setting.zeta_smooth i j)

theorem Pd_flat : energy s (A.setting.list A.setting.Pd) ≤ ENNReal.ofReal (Low.vCost K₀ * η) := by
  have he : A.setting.list A.setting.Pd =
      A.setting.list A.setting.kappa - A.setting.list A.setting.zeta := by
    funext z
    simp only [Hodge.Setting.list,Hodge.Geometry.Pd,Pi.sub_apply,map_sub]
  have h₁ := A.flat_size (CutTrace.kappa_smooth A.setting) A.kappa
  have h₂ := A.flat_size A.setting.zeta_smooth A.zeta
  rw [he]
  refine (Low.energy_sub A.duration (h₁.trans_lt ENNReal.ofReal_lt_top)
    (h₂.trans_lt ENNReal.ofReal_lt_top)).trans
      ((mul_le_mul_right (add_le_add h₁ h₂) _).trans_eq ?_)
  rw [Low.vCost,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  ring

theorem Pd_energy : A.setting.energy (A.setting.list A.setting.Pd) ≤
    ENNReal.ofReal (smoothCost (traceCost K₀) (0+1) * Low.vCost K₀ * η) := by
  rw [mul_assoc,ENNReal.ofReal_mul (smoothCost_pos _ _).le]
  exact (A.comparison_smooth A.Pd_smooth).2.trans (mul_le_mul_right A.Pd_flat _)

theorem Gd_eq {z : PlaneEvent} (hz : z ∈ Planar.strip s) :
    A.setting.list A.setting.Gd z = A.setting.n z • Defect.contract
      (A.setting.list A.setting.χ z) (A.setting.list A.setting.Pd z) := by
  apply PiLp.ext
  intro i
  simp only [Hodge.Setting.list,Hodge.Geometry.Gd,map_smul,PiLp.smul_apply,Defect.contract_apply,
    Defect.one]
  rw [A.setting.dot_eq hz (A.setting.ortho hz)]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (· * _) (Massive.stf_component
    (A.family.leaf ⟨z.1,hz.1⟩) z.2 (A.setting.χ z) (i 0) j).symm

theorem Gd_bound : Xq C .two (restrict s (A.setting.list A.setting.Gd)) ≤
    ENNReal.ofReal (Defect.errorCost K₀ * η) := by
  obtain ⟨U⟩ := (Massive.EnergySpace.components_iff A.duration).mp
    ((Sharp.Euclidean.energy_finite_iff _).mp (A.chi_flat.trans_lt ENNReal.ofReal_lt_top))
  obtain ⟨V⟩ := (Massive.EnergySpace.components_iff A.duration).mp
    ((Sharp.Euclidean.energy_finite_iff _).mp (A.Pd_flat.trans_lt ENNReal.ofReal_lt_top))
  have hh := (Massive.EnergyProduct.components C Defect.contract A.duration U V.mem.1 V.spatial).2
  have hx : eLpNorm V.section₁ 2 (time s) ≤ V.size := le_trans le_self_add le_self_add
  let G := Massive.EnergyProduct.restrict s fun z => Defect.contract
    (A.setting.list A.setting.χ z) (A.setting.list A.setting.Pd z)
  have he : restrict s (A.setting.list A.setting.Gd) = (fun z => A.n z.1 z.2 • G z) :=
    funext fun z => A.Gd_eq (z := (z.1,z.2)) (ClosedData.mem z.1.property)
  rw [he]
  have h₁ := (le_add_self.trans hh).trans (mul_le_mul' (mul_le_mul_right A.chi_flat _)
    (hx.trans ((V.energy_bounds A.duration).1.trans A.Pd_flat)))
  refine (A.lapse_product G).trans ((mul_le_mul_right h₁ _).trans ?_)
  have hn := A.positive
  have ha := Low.flat_pos K₀ 2
  have hb := Low.vCost_pos K₀
  have hc := Massive.Multiplier.cost_pos
  have hd := Massive.EnergyProduct.flatCost_pos (finrank ℝ Defect.Two) (finrank ℝ Defect.One)
  have hf : 0 < coeffBound K₀ := by unfold coeffBound; positivity
  rw [← ofReal_norm]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcost : 0 ≤ Defect.errorCost K₀ := by unfold Defect.errorCost; positivity
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (mul_nonneg hcost hn.le) A.input.size.2)
  unfold Defect.errorCost
  ring

theorem d_gradient :
    (∀ z ∈ ClosedData.cylinder 0 s X,
      Hodge.Geometry.dP (A.setting.n * A.setting.defect) z =
        A.setting.Dt A.setting.Pd z + A.setting.Gd z) ∧
    A.setting.energy (A.setting.list A.setting.Pd) +
      Xq C .two (restrict s (A.setting.list A.setting.Gd)) ≤ ENNReal.ofReal (Defect.cost K₀ * η) := by
  refine ⟨fun _ hz => A.setting.gradient_defect hz,(add_le_add A.Pd_energy A.Gd_bound).trans ?_⟩
  have hn := A.positive
  have hw := Low.vCost_pos K₀
  have hc := smoothCost_pos (traceCost K₀) (0+1)
  have hh : 0 ≤ Defect.errorCost K₀ := by
    have ha := Low.flat_pos K₀ 2
    have hb := Massive.Multiplier.cost_pos
    have hd := Massive.EnergyProduct.flatCost_pos (finrank ℝ Defect.Two) (finrank ℝ Defect.One)
    unfold Defect.errorCost coeffBound
    positivity
  rw [Defect.cost,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]

end SmallFace
end Curvature.Optical.Bootstrap
