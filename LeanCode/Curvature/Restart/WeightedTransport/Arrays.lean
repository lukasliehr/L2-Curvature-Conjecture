import Curvature.Restart.WeightedTransport.Errors

/-!
# Uniform constants for ordered arrays

Select one constant for the entire four-array error and all
coordinate directions. Taking the sum over all coordinates costs
only fixed numerical factors.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency true

namespace Transport
variable {Λ M : ℝ}
local notation "S" => Sample Λ M
local notation "one" => (fun _ : S => (1:ℝ))

theorem array_bound {ι : Type*} [Fintype ι] {f : S → EuclideanSpace ℝ ι}
    (h : ∀ i, Bound E (fun z => f z i)) : Bound E (fun z => ‖f z‖) := by
  have hh := Bound.sum (F := fun i z => |f z i|) (fun i =>
    (h i).mono fun _ => (abs_abs _).le)
  refine hh.mono fun z => ?_
  simp only [abs_norm]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => |f z i|) (fun _ _ => abs_nonneg _)

def allErrors (z : S) :=
  ‖Farray z.k z.n z.x‖ + ‖Garray z.g z.k z.n z.x‖ + ‖Varray z.g z.n z.x‖ +
    ‖(WithLp.toLp 2 fun i : Idx × Idx => momentumError z.g z.k i.1 i.2 z.x : Array2)‖

theorem error_bound (Λ M : ℝ) : Bound (E (Λ := Λ) (M := M)) allErrors := by
  have hf : Bound E (fun z : Sample Λ M => ‖Farray z.k z.n z.x‖) :=
    array_bound (f := fun z => Farray z.k z.n z.x) fun i => F_bound i.1 i.2.1 i.2.2.1 i.2.2.2
  have hg : Bound E (fun z : Sample Λ M => ‖Garray z.g z.k z.n z.x‖) :=
    array_bound (f := fun z => Garray z.g z.k z.n z.x) fun i => G_bound i.1 i.2.1 i.2.2
  have hv : Bound E (fun z : Sample Λ M => ‖Varray z.g z.n z.x‖) :=
    array_bound (f := fun z => Varray z.g z.n z.x) fun i => V_bound i.1 i.2
  have hd := array_bound (f := fun z : Sample Λ M =>
    (WithLp.toLp 2 fun i : Idx × Idx => momentumError z.g z.k i.1 i.2 z.x : Array2))
      fun i => momentum_bound i.1 i.2
  exact ((hf.add hg).add hv).add hd

def scale (Λ M : ℝ) := (error_bound Λ M).choose

theorem scale_nonneg (Λ M : ℝ) : 0 ≤ scale Λ M := (error_bound Λ M).choose_spec.1

theorem expanded_array (Λ M : ℝ) : Bound (E (Λ := Λ) (M := M))
    (fun z => ‖(WithLp.toLp 2 fun i : Idx × Idx =>
      expanded z.g z.k z.n i.1 i.2 z.x : Array2)‖) :=
  array_bound (f := fun z => (WithLp.toLp 2 fun i : Idx × Idx =>
    expanded z.g z.k z.n i.1 i.2 z.x : Array2)) fun i => expanded_bound i.1 i.2

end Transport

open Transport

namespace Evolution
variable {R Λ M b t : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {x : X}
    (h : Evolution R Λ M b g k n) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)

include h ht hx

theorem error_le :
    ‖Farray (k t) (n t) x‖ + ‖Garray (g t) (k t) (n t) x‖ +
      ‖Varray (g t) (n t) x‖ + ‖𝒟array (g t) (k t) x‖ ≤
        scale Λ M * error (g t) (k t) (n t) x := by
  let z : Sample Λ M := ⟨R,g t,k t,n t,x,h.slice t ht,hx⟩
  have he : 𝒟array (g t) (k t) x = (WithLp.toLp 2 fun i : Idx × Idx =>
      momentumError z.g z.k i.1 i.2 z.x : Array2) := by
    ext i
    exact h.divergence_K ht hx i.1 i.2
  rw [he]
  refine le_trans ?_ ((error_bound Λ M).choose_spec.2 z)
  exact le_abs_self _

end Evolution

end Curvature.Restart.Exterior
