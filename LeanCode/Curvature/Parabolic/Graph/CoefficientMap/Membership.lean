import Curvature.Parabolic.Graph.CoefficientMap.Jet
import Curvature.Parabolic.GraphCoefficients.Bilinear

/-!
# Uniform bounds on the ambient Cartesian derivatives

The metric itself is compared to the identity only at order zero.
For nonempty words the shift disappears. Each mixed Cartesian
partial is charged once in the data size.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open RicciCoordinates (form grad)
open Sobolev (axis directional coordinateDirections multiplicity)

variable {R M ρ : ℝ} {g k : Field} {n : ℕ}

theorem mixed_direction {f : Field} (hf : ContDiff ℝ ∞ f) (l : List (Fin 3)) :
    directional (l.map axis) f = Mixed.derivs axis (multiplicity l) f := by
  rw [Mixed.derivs_axis]
  have hs := (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl l.length)).contDiffOn
    (s := univ)
  exact funext fun x => Sobolev.directional_perm isOpen_univ hs (by simp)
    (Sobolev.coordinateDirections_perm l) (mem_univ x)

variable (h : Data R g k)
include h

theorem data_bound (hm : size n g k ≤ M) (l : List (Fin 3)) (hl : l.length ≤ n)
    (x : Ambient) :
    ‖directional (l.map axis) (fun y => g y - 1) x‖ +
      ‖directional (l.map axis) k x‖ ≤ M := by
  rw [mixed_direction (h.metric.sub contDiff_const),mixed_direction h.tensor]
  refine (h.entry_le (Sobolev.mem_indices.mpr ?_) x).trans hm
  have he := (Sobolev.coordinateDirections_perm l).length_eq
  rw [List.length_map,Sobolev.coordinateDirections_length] at he
  exact he.symm.trans_le hl

theorem metric_bound (hm : size n g k ≤ M) (l : List (Fin 3)) (hp : 0 < l.length)
    (hl : l.length ≤ n) (x : Ambient) : ‖directional (l.map axis) g x‖ ≤ M := by
  have he := (Sobolev.coordinateDirections_perm l).length_eq
  rw [List.length_map,Sobolev.coordinateDirections_length] at he
  have hn : multiplicity l ≠ 0 := by
    intro hh
    rw [hh] at he
    exact hp.ne' (he.trans (by simp))
  have hb := (h.entry_le (Sobolev.mem_indices.mpr (he.symm.trans_le hl)) x).trans hm
  rw [entry_nonzero _ _ hn] at hb
  rw [mixed_direction h.metric]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans hb

theorem ambient_bounds (hg : deviation g ≤ 1/4) (x v : Ambient) :
    form (g x) v v ∈ Icc ((3/4:ℝ)*‖v‖^2) ((5/4:ℝ)*‖v‖^2) := by
  have hh := (form_bound (g x - 1) v v).trans
    (mul_le_mul_of_nonneg_right ((h.deviation_le x).trans hg) (mul_self_nonneg ‖v‖))
  rw [form_sub,form_one,real_inner_self_eq_norm_sq,← sq] at hh
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem J_compact (hg : deviation g ≤ 1/4) (hm : size (n+1) g k ≤ M)
    {w : Source} (hp : ‖direction w‖ ≤ ρ) : J g k w ∈ compactSet ρ M := by
  refine ⟨?_,?_,?_,hp⟩
  · rw [G_J h]
    exact ambient_bounds h hg _
  · intro i
    rw [D_J h]
    exact metric_bound h hm [i] (by simp) (by simp) _
  · rw [K_J h]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      (data_bound h hm [] (Nat.zero_le _) (position w))

end Curvature.Parabolic.Graph.Coefficient
