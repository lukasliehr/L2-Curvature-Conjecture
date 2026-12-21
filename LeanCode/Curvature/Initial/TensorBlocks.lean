import Curvature.Initial.TensorLeaf
import Curvature.Initial.TensorBlocks.Complex
import Curvature.Initial.Dyadic

/-!
# Geometric Littlewood–Paley projections

Definition `PI:defLP`. The real profile can be supplied before
choosing the plane or the tensor power, including the profile already
fixed for a family by `Initial.Dyadic`.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Initial.TensorBlocks
open Heat Heat.Profile TensorLeaf
attribute [local instance] InnerProductSpace.complexToReal

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000

/-- Single default choice for families without a prescribed profile. -/
def common := (profile_exists 64).choose

theorem common_moments : Moments 64 common := (profile_exists 64).choose_spec

variable (n : ℝ → ℝ) {c : ℝ} (g : Plane.Comparable c) (m : ℕ)

def Q (j : ℤ) := integralOp (F g m) n j
def P (j : ℤ) := integralOp (F g m) (band n) j
def below (j : ℤ) := Q n g m (j-1)

def realQ (j : ℤ) := (realF g m).flow.Q n j
def realP (j : ℤ) := (realF g m).flow.P n j
def realBelow (j : ℤ) := (realF g m).flow.below n j

variable {n}

theorem Q_apply (h : Moments 64 n) (j : ℤ) (x : H g m) :
    IntegrableOn (fun s => dilate n j s • (F g m).heat s x) Time ∧
    Q n g m j x = ∫ s in Time, dilate n j s • (F g m).heat s x :=
  integral_apply _ h.profile _ _

theorem P_apply (h : Moments 64 n) (j : ℤ) (x : H g m) :
    IntegrableOn (fun s => dilate (band n) j s • (F g m).heat s x) Time ∧
    P n g m j x = ∫ s in Time, dilate (band n) j s • (F g m).heat s x :=
  integral_apply _ (band_profile h) _ _

theorem P_eq (h : Moments 64 n) (j : ℤ) :
    P n g m j = Q n g m j - Q n g m (j-1) := difference _ h j

theorem realP_eq (h : Moments 64 n) (j : ℤ) :
    realP n g m j = realQ n g m j - realQ n g m (j-1) :=
  (realF g m).flow.P_eq h j

theorem low (n : ℝ → ℝ) :
    below n g m 0 = Q n g m (-1) ∧ realBelow n g m 0 = realQ n g m (-1) :=
  ⟨rfl,rfl⟩

theorem restrictions (h : Moments 64 n) (j : ℤ) (x : (realF g m).ambient.fixed) :
    (realQ n g m j x : H g m) = Q n g m j x ∧
    (realP n g m j x : H g m) = P n g m j x ∧
    (realBelow n g m j x : H g m) = below n g m j x :=
  ⟨restrict _ h.profile j x,restrict _ (band_profile h) j x,
   restrict _ h.profile (j-1) x⟩

theorem prescribed (D : Dyadic) (j : ℤ) (x : H g m) :
    P D.n g m j = Q D.n g m j - Q D.n g m (j-1) ∧
    P D.n g m j x = ∫ s in Time, dilate D.m j s • (F g m).heat s x :=
  ⟨P_eq g m D.moments j,(P_apply g m D.moments j x).2⟩

end Curvature.Initial.TensorBlocks
