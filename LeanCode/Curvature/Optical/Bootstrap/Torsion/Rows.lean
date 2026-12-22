import Curvature.Optical.Bootstrap.Torsion.Rows.Geometry
import Curvature.Optical.Bootstrap.Resolvent.Summands.First
import Curvature.Optical.Bootstrap.GraphPair.Real

/-!
# Scalar pair of the weighted torsion

Step 1 of `st:fd112-2:torsion` before substituting the potential
and curvature error. The reflection changes only the sign of rho.
The open-slab identity and its product-measure version use the
same real lists and the same ordering of covariant slots.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Torsion

open Sharp (X Cutoff slab openSlab)
open Heat (Profiles)
open Heat.Parameter (Time)
open Massive.FaceTraces.Inputs (grad)
open Resolvent (first first_zero first_one)
open GraphPair (scalarDatum)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem product (hc : z ∈ Planar.strip s) :
    first.contract (grad A.setting (A.setting.n • A.setting.list A.setting.zeta) z) =
      A.setting.n z • first.contract (grad A.setting (A.setting.list A.setting.zeta) z) +
        lapse A z := by
  apply PiLp.ext
  intro i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · simp only [first_zero,weighted_entry A hc,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      lapse,covectors_zero,Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_comm _ _
  · simp only [first_one,weighted_entry A hc,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      lapse,covectors_one]
    ring

theorem equation (hz : z ∈ openSlab s) :
    first.contract (grad A.setting (A.setting.n • A.setting.list A.setting.zeta) z) =
      massSlot (A.setting.n z * A.mass z / 2) + reflect (scalarDatum A z) +
        A.setting.n z • quadratic A z + lapse A z := by
  rw [product A (Hodge.Geometry.inside hz.1)]
  refine congrArg (· + lapse A z) ?_
  apply PiLp.ext
  intro i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · simp only [PiLp.smul_apply,smul_eq_mul,PiLp.add_apply,first_zero,divergence A hz,
      massSlot_zero,reflect_zero]
    change _ = A.setting.n z * A.mass z / 2 + -(A.setting.n z * A.setting.ρ z) + _
    ring
  · simp only [PiLp.smul_apply,smul_eq_mul,PiLp.add_apply,first_one,curl A hz,
      massSlot_one,reflect_one]
    change _ = 0 + A.setting.n z * CutTrace.sigma A.setting z + _
    ring

theorem rows {t : Time s} (ht : t.val ∈ Ioo 0 s) (x : X) :
    first.contract (Resolvent.rows (A.family.leaf t)
      (fun y => A.setting.n (t,y) • A.setting.list A.setting.zeta (t,y)) x) =
      massSlot (A.setting.n (t,x) * A.mass (t,x) / 2) + reflect (scalarDatum A (t,x)) +
        A.setting.n (t,x) • quadratic A (t,x) + lapse A (t,x) := by
  have he := equation A (z := (t,x)) ⟨ht,mem_univ _⟩
  rw [Resolvent.grad_rows] at he
  exact he

theorem equation_ae :
    ∀ᵐ z ∂slab s, first.contract (grad A.setting (A.setting.n • A.setting.list A.setting.zeta) z) =
      massSlot (A.setting.n z * A.mass z / 2) + reflect (scalarDatum A z) +
        A.setting.n z • quadratic A z + lapse A z := by
  rw [Sharp.slab_open]
  exact (ae_restrict_mem (openSlab s).isOpen.measurableSet).mono fun _ hz => equation A hz

theorem weighted_gradient_ae :
    ∀ᵐ z ∂slab s, ∀ i j : Fin 2, A.weightedGradient z ![i,j] =
      grad A.setting (A.setting.n • A.setting.list A.setting.zeta) z i ![j] := by
  rw [Sharp.slab_open]
  exact (ae_restrict_mem (openSlab s).isOpen.measurableSet).mono fun _ hz => weighted_gradient A hz

end Curvature.Optical.Bootstrap.Torsion
