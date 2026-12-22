import Curvature.Heat.Parameter.Algebra
import Curvature.Heat.Parameter.Energy

/-!
# Reading the real form and its resolvent in unweighted list coordinates

The bundle is the real tensor bundle in the frame coordinates. Its
connection acts on every slot, including the empty list of slots.
The fixed comparison constant is only used to read a single leaf.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Heat.Parameter

open Sharp.Frame (Leaf ListSpace)
open Sharp.Frame.Leaf (Test)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000

abbrev Lists (r : ℕ) := Sobolev.L2Class 2 (ListSpace r)

variable {c : ℝ} {b : ℝ≥0∞} (P : Leaf c b) {r : ℕ}

def testClass (f : Test r) : Lists r :=
  (show MemLp f 2 volume from
    f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f

theorem testClass_ae (f : Test r) : ⇑(testClass f) =ᵐ[volume] f := MemLp.coeFn_toLp _

/-- Bounded component equivalence for one parameter. -/
def S (r : ℕ) : ((P.bundle r).realForm P.P).ambient.fixed ≃L[ℝ] Lists r :=
  (P.realIso r).symm.toContinuousLinearEquiv.trans (P.read r)

def op (r : ℕ) : Symbol →ₐ[ℝ] (Lists r →L[ℝ] Lists r) :=
  (S P r).conjContinuousAlgEquiv.toAlgEquiv.toAlgHom.comp ((P.bundle r).realForm P.P).op

theorem op_apply (g : Symbol) (u : Lists r) :
    op P r g u = S P r (((P.bundle r).realForm P.P).op g ((S P r).symm u)) := rfl

theorem op_continuous (r : ℕ) : Continuous (op P r) :=
  (S P r).conjContinuousAlgEquiv.continuous.comp ((P.bundle r).realForm P.P).op_continuous

theorem read_lift (v : Test r) :
    S P r (((P.bundle r).realForm P.P).iota (P.lift v)) = testClass v :=
  Lp.ext ((P.read_lift v).trans (testClass_ae v).symm)

include P in
theorem testClass_dense (r : ℕ) : DenseRange (testClass (r := r)) := by
  have hd : DenseRange (P.lift (r := r)) := fun u => by
    obtain ⟨f,hf⟩ := P.approximate u
    exact mem_closure_of_tendsto hf (.of_forall fun n => mem_range_self (f n))
  have h := (P.read r).surjective.denseRange.comp
    ((P.include₁_dense r).comp hd (P.include₁ r).continuous) (P.read r).continuous
  apply h.mono
  rintro _ ⟨v,rfl⟩
  exact ⟨v,(read_lift P v).symm⟩

theorem unread_lift (v : Test r) :
    (S P r).symm (testClass v) = ((P.bundle r).realForm P.P).iota (P.lift v) :=
  (S P r).symm_apply_eq.mpr (read_lift P v).symm

theorem iota_norm (w : P.Space r) : ‖((P.bundle r).realForm P.P).iota w‖ = ‖P.include₁ r w‖ :=
  (P.include₁_norm r w).symm

theorem pivot_lift (v : Test r) : pivotSq P v = ‖((P.bundle r).realForm P.P).iota (P.lift v)‖ ^ 2 := by
  have hv : pivotSq P v = ‖P.include₁ r (P.lift v)‖ ^ 2 := by
    rw [Lp.norm_def,eLpNorm_congr_ae (P.lift_ae v)]
    rfl
  exact hv.trans (congrArg (fun x : ℝ => x ^ 2) (iota_norm P (P.lift v)).symm)

theorem pivot_test (f : Test r) :
    ‖(S P r).symm (testClass f)‖ = √(pivotSq P f) :=
  (congrArg norm (unread_lift P f)).trans ((Real.sqrt_sq (norm_nonneg _)).symm.trans
    (congrArg Real.sqrt (pivot_lift P f).symm))

def minimizer (f : Test r) : P.Space r := solution ((P.bundle r).realForm P.P) (((P.bundle r).realForm P.P).iota (P.lift f))

theorem minimizer_value (f : Test r) :
    S P r (((P.bundle r).realForm P.P).iota (minimizer P f)) = op P r coord (testClass f) :=
  (congrArg (S P r) (solution_value ((P.bundle r).realForm P.P) (((P.bundle r).realForm P.P).iota (P.lift f)))).trans
    (congrArg (fun y => S P r (((P.bundle r).realForm P.P).op coord y)) (unread_lift P f).symm)

theorem trial_difference (f v : Test r) :
    pivotSq P (v-f) = ‖((P.bundle r).realForm P.P).iota (P.lift v) - ((P.bundle r).realForm P.P).iota (P.lift f)‖ ^ 2 :=
  (pivot_lift P (v-f)).trans (congrArg (fun x => ‖x‖ ^ 2)
    ((congrArg ((P.bundle r).realForm P.P).iota (P.lift_sub v f)).trans (map_sub ((P.bundle r).realForm P.P).iota _ _)))

def minimum (f : Test r) := ‖((P.bundle r).realForm P.P).iota (P.lift f)‖ ^ 2 - ‖minimizer P f‖ ^ 2

theorem minimizer_identity (f v : Test r) :
    energy P f v = dist (P.lift v) (minimizer P f) ^ 2 + minimum P f := by
  have he := (P.graph_norm (P.lift v)).trans
    (congrArg₂ (fun x y : ℝ => x ^ 2 + y ^ 2) (iota_norm P (P.lift v)).symm
      (P.gradient_lift_norm v))
  exact (congrArg (fun x => x + (eLpNorm (P.gradLength v) 2 P.P.μ).toReal ^ 2)
    (trial_difference P f v)).trans (error_identity ((P.bundle r).realForm P.P) (((P.bundle r).realForm P.P).iota (P.lift f)) (P.lift v) he)

end Curvature.Heat.Parameter
