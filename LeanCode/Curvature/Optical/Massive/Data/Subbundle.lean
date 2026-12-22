import Curvature.Optical.Massive.Data.Basic

/-!
# Smooth range of the orthogonal projection

The finite-dimensional image has constant rank on the plane.
Projecting any basis at the center gives smooth sections that are
a basis on a neighborhood. This also works for the zero subspace.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Projection

open Sharp (X)
open Sharp.Frame (Leaf)

variable {ι : Type*} [Fintype ι] {K : ℝ} {L : Leaf K} {p q : ι → ℕ} (R : Projection L p q)

def compare (x y : X) : R.fibre x →ₗ[ℝ] R.fibre y :=
  (R.project y).toLinearMap.comp (R.fibre x).subtype

theorem compare_injective {x y : X} (h : ‖R.P x - R.P y‖ < 1) :
    Function.Injective (R.compare x y) := by
  intro u v huv
  have he : R.P y u.val = R.P y v.val := congrArg Subtype.val huv
  by_contra hn
  have hp : 0 < ‖u.val - v.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (mt Subtype.ext hn))
  have hh := (R.P x - R.P y).le_opNorm (u.val - v.val)
  rw [sub_apply,map_sub,map_sub,R.mem.mp u.property,R.mem.mp v.property,
    he,sub_self,sub_zero] at hh
  exact ((mul_lt_mul_of_pos_right h hp).trans_eq (one_mul _)).not_ge hh

theorem rank_eq (x y : X) : finrank ℝ (R.fibre x) = finrank ℝ (R.fibre y) := by
  have hh : IsLocallyConstant (fun x => finrank ℝ (R.fibre x)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    have he := (R.smooth.continuous.tendsto a).eventually
      (Metric.ball_mem_nhds (R.P a) zero_lt_one)
    filter_upwards [he] with b hb
    rw [dist_eq_norm] at hb
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective (R.compare_injective hb))
      (LinearMap.finrank_le_finrank_of_injective
        (R.compare_injective ((norm_sub_rev _ _).trans_lt hb)))
  exact hh.apply_eq_of_preconnectedSpace x y

theorem local_basis {κ : Type*} (x : X) (e : Basis κ ℝ (R.fibre x)) :
    (∀ i, ContDiff ℝ ∞ (fun y => R.P y (e i).val)) ∧
    ∀ᶠ y in 𝓝 x, ∃ d : Basis κ ℝ (R.fibre y), ∀ i, (d i).val = R.P y (e i).val := by
  refine ⟨fun _ => R.smooth.clm_apply contDiff_const,?_⟩
  filter_upwards [(R.smooth.continuous.tendsto x).eventually
    (Metric.ball_mem_nhds (R.P x) zero_lt_one)] with y hy
  rw [dist_eq_norm,norm_sub_rev] at hy
  have hi := R.compare_injective hy
  let f := LinearEquiv.ofBijective (R.compare x y) ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (R.rank_eq x y)).mp hi⟩
  exact ⟨e.map f,fun i => by rw [Basis.map_apply]; rfl⟩

end Curvature.Optical.Massive.Projection
