import Curvature.Optical.Bootstrap.Resolvent.Optical.Trace
import Curvature.Optical.Bootstrap.Resolvent.Data
import Curvature.Optical.Bootstrap.Torsion.Rows.Gradient

/-!
# Weighted classical gradients in the slab pivot

In step 2 of `st:fd112-2:torsion`, the lapse is bounded by one
and its spatial derivative is bounded pointwise on the selected
face. Apply the row product rule to the smooth energy representative
before using the distributional equation for the mass.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Heat (Profiles)
open Massive.FaceTraces.Inputs (grad grad_smooth)
open Massive.Commutator (list_smooth)
open BroadFace.Chart (dP)

variable {s K₀ h η : ℝ} {C : Cutoff} {p : Profiles} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem gradient_mem {r : ℕ} {u : PlaneEvent → ListSpace r}
    (hu : ContDiffOn ℝ ∞ u (Planar.strip s)) (he : A.setting.energy u < ⊤) :
    MemLp (gradient A u) 2 (slab s) := by
  obtain ⟨v,_⟩ := A.setting.energy_finite.mp he
  have hg := classical_gradient_mem A hu he
  refine memLp_piLp_iff.mpr fun i => ?_
  refine ((v.mem.norm.const_mul (K₀*η)).add (hg.eval_piLp i).norm).mono' ?_ ?_
  · rw [Sharp.slab_closed]
    have hc := (contDiffOn_piLp 2).mp (grad_smooth A.setting (A.setting.n_smooth.smul hu)) i
    exact hc.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  filter_upwards [RaySup.mem_strip s] with z hz
  have hd : ‖A.setting.list (dP A.setting.n) z ![i]‖ ≤ K₀*η := by
    refine (PiLp.norm_apply_le _ _).trans ?_
    rw [← A.setting.list_length _ hz]
    exact A.dn_point hz
  have hn := A.lapse_value hz
  rw [gradient,Torsion.grad_product A hu hz i]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hn.1)]
  exact add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hn.2)

theorem zeta_gradient_mem :
    MemLp (gradient A (A.setting.list A.setting.zeta)) 2 (slab s) := by
  have he : A.setting.energy (A.setting.list A.setting.zeta) ≤ ENNReal.ofReal (faceCost K₀ * η) :=
    le_trans (le_trans le_self_add le_self_add) A.zeta
  exact gradient_mem A (list_smooth A.setting A.setting.zeta_smooth) (he.trans_lt ENNReal.ofReal_lt_top)

end Curvature.Optical.Bootstrap.Resolvent
