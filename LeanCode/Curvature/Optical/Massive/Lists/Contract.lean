import Curvature.Optical.Massive.Lists.Pivot
import Curvature.Optical.Massive.Lists.Norm
import Curvature.Optical.Massive.Lists.Extension

/-!
# Contracting the compact graph by the parallel projection

The energy is the finite sum of the actual component graph
energies. After changing the derivative slot to an orthonormal
basis, applying the parallel projection decreases every term.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {ι : Type*} [Fintype ι] {K : ℝ} {p q : ι → ℕ} {L : Leaf K}

namespace Graph

variable (L)

theorem integrand (f : Tests p q) (x : X) :
    (∑ i, energy L (f i) x) =
      ‖pack f x‖ ^ 2 + ∑ a, ‖derivative L p q (pack f) x (direction L x a)‖ ^ 2 := by
  have he (v : Ambient p q) : ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  simp only [energy,Finset.sum_add_distrib,he]
  rw [Finset.sum_comm (f := fun i a => ‖L.derivative (f i) x (direction L x a)‖ ^ 2)]
  rfl

theorem lift_energy_sum (f : Tests p q) :
    ‖lift L f‖ ^ 2 = ∫ x, ∑ i, energy L (f i) x ∂L.P.μ := by
  rw [norm_sq,integral_finsetSum _ (fun i _ => energy_integrable L (f i))]
  exact Finset.sum_congr rfl fun i _ => lift_energy L (f i)

end Graph

namespace Projection
open Graph (lift pack inclusion)
variable (R : Projection L p q)

def projectTest (f : Tests p q) : Tests p q :=
  Graph.tests (R.project_smooth (Graph.pack_smooth f)) (R.project_compact (Graph.pack_compact f))

theorem pack_project (f : Tests p q) (x : X) :
    pack (R.projectTest f) x = R.P x (pack f x) := rfl

theorem energy_le (f : Tests p q) (x : X) :
    (∑ i, Graph.energy L (R.projectTest f i) x) ≤ ∑ i, Graph.energy L (f i) x := by
  rw [Graph.integrand,Graph.integrand,R.pack_project]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (R.norm_le x _) 2)
    (Finset.sum_le_sum fun a _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (R.contract_derivative (Graph.pack_smooth f) x _) 2

theorem lift_project_le (f : Tests p q) : ‖lift L (R.projectTest f)‖ ≤ ‖lift L f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hi (g : Tests p q) : Integrable (fun x => ∑ i, Graph.energy L (g i) x) L.P.μ :=
    integrable_finsetSum _ fun i _ => Graph.energy_integrable L (g i)
  exact (Graph.lift_energy_sum L (R.projectTest f)).trans_le
    ((integral_mono (hi _) (hi _) (R.energy_le f)).trans_eq (Graph.lift_energy_sum L f).symm)

theorem project_lift (f : Tests p q) :
    inclusion L p q (lift L (R.projectTest f)) = R.onPivot (inclusion L p q (lift L f)) := by
  apply Lp.ext
  refine (Graph.inclusion_lift L (R.projectTest f)).trans
    (EventuallyEq.trans ?_ (R.onPivot_ae _).symm)
  filter_upwards [Graph.inclusion_lift L f] with x hx
  rw [hx,R.pack_project]

theorem graph_extension :
    ∃ B : FullGraph L p q →L[ℝ] FullGraph L p q,
      (∀ u, inclusion L p q (B u) = R.onPivot (inclusion L p q u)) ∧ ∀ u, ‖B u‖ ≤ ‖u‖ :=
  Sums.extension_sum (H := fun i => L.Space (p i + q i)) (Y := FullPivot L p q) (Z := Tests p q)
    (inclusion L p q) R.onPivot (lift L) (fun f => lift L (R.projectTest f))
    (Graph.injective L p q) (Graph.approximate L) (Graph.lift_sub L) R.project_lift R.lift_project_le

end Projection
end Curvature.Optical.Massive
