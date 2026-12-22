import Curvature.Exterior.Column.Reflected.Derivative

/-!
# The reflected reference cylinder

Step 2 of `st:fd094-1:comparison`. The cylinder height and derivative
cap are both one, independently of the centre. The reference induces
the unreflected first form and the negative of the unreflected second
form on the zero slice.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Column.Reflected

open Einstein (X SpatialVector Sym point spacePart metric)
open Einstein.FixedCylinder (Development)
open Registration.EndModel (Cylinder Base)
open Registration.SmallGraph (entryLength)
open ModelScales (column)

variable {τ a K δ R η S : ℝ} {M : ℕ → ℝ} {h k : Einstein.ConstraintFields.Field}
    {V : Set X} {G : X → Sym 4} {p : SpatialVector}
    (d : Development τ a M h k V G) (e : ModelData.Matching τ a M h k G)
    (hc : ∀ q, 0 < M q) (hb : ModelScales.Bounds K δ (M 0) (M 1) τ R η S a)
    (hp : p ∈ ball (0:SpatialVector) (1/2))

include d e hc hb hp

theorem cylinder : Cylinder 1 1 (model (column δ R) p G) := by
  let ρ := column δ R
  let A := model ρ p G
  have hm := maps d hb.column_mem hp
  have he (z) (hz : z ∈ box) : ‖metric G (C ρ p z) - flat‖ ≤ 1/400 :=
    (low d hc hb hp hz).1
  have hf (z) (hz : z ∈ box) : ‖A z - flat‖ ≤ 1/400 := close (he z hz)
  have hg := regular d hm he
  refine ⟨zero_lt_one,⟨fun z hz => norm_le (hf z hz),?_,fun _ hz => row e hb.column_mem hp hz,
    hg.symm,fun z hz => timelike (hf z hz)⟩,hg,?_,fun _ hz => vacuum d hm he hz,
    fun z hz => inverse_le (hf z hz),?_,fun z hz _ v hv => lower (hf z hz) v hv⟩
  · intro z hz
    have hh : point 0 (spacePart z) ∈ box := ⟨by simp,by simpa using hz.2⟩
    refine (norm_sub_le_norm_sub_add_norm_sub _ flat _).trans ?_
    rw [norm_sub_rev flat]
    exact (add_le_add (hf _ hz) (hf _ hh)).trans (by norm_num)
  · intro z hz w hw hn
    exact (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (by norm_num : (0:ℝ) < 4)).trans_le
      (lower (hf _ hz) w hw)
  intro z hz
  rw [length d (hm hz) hb.column_mem.1.le]
  exact (mul_le_of_le_one_right hb.column_mem.1.le (low d hc hb hp hz).2).trans
    ((le_min_iff.mp hb.column_mem.2).1.trans (by norm_num))

theorem matched : Cylinder 1 1 (model (column δ R) p G) ∧
    Base (model (column δ R) p G)
      (fun x => RicciCoordinates.form (h (p + column δ R • x)))
      (fun x => RicciCoordinates.form (column δ R • k (p + column δ R • x))) :=
  ⟨cylinder d e hc hb hp,base d e hb.column_mem hp⟩

end Curvature.Exterior.Column.Reflected
