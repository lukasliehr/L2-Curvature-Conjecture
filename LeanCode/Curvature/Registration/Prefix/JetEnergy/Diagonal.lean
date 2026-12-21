import Curvature.Registration.Prefix.Jets.Norms
import Curvature.ScalarRegion.ConnectionProducts.Action
import Curvature.ScalarRegion.ConnectionProducts.Hessian

/-!
# The actual covariant wave source

In `jet:energy` the signed trace acts on the two newest derivative
slots. Its observer length is the Frobenius norm in the given frame.
Finiteness on a compact member requires no uniform source bound.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration

open ScalarRegion.ConnectionProducts
open Extension.Classical (Choices Setup)
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)

namespace UnitSlab

variable (R : UnitSlab true) (q : ℕ)

def jetBox := tensorBox R.C (b₄).toBasis (R.W q)

theorem jetBox_entry (p : R.M) (J : Fin (4+q) → Slot) :
    R.jetBox q p Fin.elim0 J =
      ∑ a, Connection.sign a * R.w (q+2) (Fin.cons a (Fin.cons a J)) p := by
  simp only [jetBox,tensorBox,hessian,ScalarRegion.ConnectionProducts.w,head,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg (Connection.sign a * ·) ?_
  unfold W
  rw [derivative_jet R.C.atlas R.C.metric.toSmoothMetric (b₄).toBasis q,
    derivative_jet R.C.atlas R.C.metric.toSmoothMetric (b₄).toBasis (q+1)]
  exact jet_component ..

theorem jetBox_length (q : ℕ) (p : R.M) :
    ‖R.jetBox q p‖ = √(∑ J, (R.jetBox q p Fin.elim0 J) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _),norm_sq,Fintype.sum_subsingleton _ Fin.elim0]

theorem jetBox_continuous : Continuous (fun p => ‖R.jetBox q p‖) := by
  simp_rw [R.jetBox_length,R.jetBox_entry]
  exact (continuous_finsetSum _ fun _ _ =>
    (continuous_finsetSum _ fun _ _ => continuous_const.mul
      (R.w_smooth (q+2) _).mdifferentiable.continuous).pow 2).sqrt

end UnitSlab

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

def boxNorm (q : ℕ) :=
  eLpNorm (fun p => ‖I.cap.R.jetBox q p‖) 2 (I.cap.R.dV.restrict I.D)

theorem boxNorm_finite (q : ℕ) : I.boxNorm q < ⊤ := by
  have h := I.cap.R.jetBox_continuous q
  obtain ⟨B,hB⟩ := I.compactD.exists_bound_of_continuousOn h.continuousOn
  have hμ : I.cap.R.dV I.D < ⊤ :=
    (I.cap.R.cartan.slab.dV_properties b₄).2.1 I.D I.compactD
  letI : IsFiniteMeasure (I.cap.R.dV.restrict I.D) := isFiniteMeasure_restrict.mpr hμ.ne
  exact (MemLp.of_bound (p := 2) h.measurable.aestronglyMeasurable B
    ((ae_restrict_mem (μ := I.cap.R.dV) I.compactD.measurableSet).mono hB)).2

end Family.Base
end Curvature.Registration
