import Curvature.Initial.Double.Phase
import Curvature.Initial.Double.Support
import Curvature.Geometry.LocalInverse

/-!
# Replacing one coordinate by the phase

Definition 62.1(1), `st:initial-dd:setting`. At each regular point
some coordinate differential is nonzero. The same coordinate remains
usable on a smaller open set. The inverse differential is obtained
by solving for that one missing component.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)
open Sobolev (axis sum_coord_axis)

def replace (α : Ambient →L[ℝ] ℝ) (j : Fin 3) : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient + (α - EuclideanSpace.proj j).smulRight (axis j)

def recover (α : Ambient →L[ℝ] ℝ) (j : Fin 3) (w : Ambient) : Ambient :=
  WithLp.toLp 2 fun i => if i = j then
    (w j - ∑ k ∈ Finset.univ.erase j, α (axis k) * w k) / α (axis j)
  else w i

variable {α : Ambient →L[ℝ] ℝ} {j : Fin 3}

theorem replace_apply (α : Ambient →L[ℝ] ℝ) (j : Fin 3) (v : Ambient) (i : Fin 3) :
    replace α j v i = if i = j then α v else v i := by
  change (v + (α v - v j) • axis j) i = _
  by_cases hi : i = j
  · subst i
    simp [axis]
  · simp [axis,hi]

theorem recover_replace (h : α (axis j) ≠ 0) (v : Ambient) : recover α j (replace α j v) = v := by
  apply PiLp.ext
  intro i
  simp only [recover,WithLp.ofLp_toLp]
  split_ifs with hi
  · subst i
    rw [replace_apply,if_pos rfl,div_eq_iff h,sub_eq_iff_eq_add]
    have he := congrArg α (sum_coord_axis v)
    simp only [map_sum,map_smul,smul_eq_mul] at he
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),add_comm] at he
    refine he.symm.trans (congrArg (v j * α (axis j) + ·) ?_)
    exact Finset.sum_congr rfl fun k hk => by
      rw [replace_apply,if_neg (Finset.mem_erase.mp hk).1,mul_comm]
  · rw [replace_apply,if_neg hi]

namespace Phase
variable {M : Metric} (p : Phase M)

def coordinates (j : Fin 3) :=
  extend M.Ω (fun x => x + (p.u x - x j) • axis j)

def regularSet (j : Fin 3) := {x ∈ M.Ω | fderiv ℝ p.u x (axis j) ≠ 0}

theorem open_regularSet (j : Fin 3) : IsOpen (p.regularSet j) := by
  have hc := (p.regular.continuousOn_fderiv_of_isOpen M.open_set
    (by norm_num)).clm_apply (continuousOn_const (c := axis j))
  exact hc.isOpen_inter_preimage M.open_set isClosed_singleton.isOpen_compl

variable {x : Ambient}

theorem coordinates_apply (j : Fin 3) (hx : x ∈ M.Ω) (i : Fin 3) :
    p.coordinates j x i = if i = j then p.u x else x i := by
  rw [coordinates,extend,indicator_of_mem hx]
  by_cases hi : i = j
  · subst i
    simp [axis]
  · simp [axis,hi]

theorem coordinates_smooth (j : Fin 3) : ContDiffOn ℝ 3 (p.coordinates j) M.Ω :=
  (contDiffOn_id.add ((p.regular.sub (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn).smul
    (contDiffOn_const (c := axis j)))).congr (fun _ hx => indicator_of_mem hx (fun y => y + (p.u y - y j) • axis j))

theorem coordinates_deriv (j : Fin 3) (hx : x ∈ M.Ω) :
    fderiv ℝ (p.coordinates j) x = replace (fderiv ℝ p.u x) j := by
  have hh := (p.diff hx).hasFDerivAt.sub (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).add (hh.smul_const (axis j))
  exact (hd.congr_of_eventuallyEq ((M.open_set.eventually_mem hx).mono
    fun _ hy => indicator_of_mem hy _)).fderiv

theorem index (hx : x ∈ M.Ω) : ∃ j, x ∈ p.regularSet j := by
  by_contra! h
  have he (j) : fderiv ℝ p.u x (axis j) = 0 := by
    by_contra hn
    exact h j ⟨hx,hn⟩
  apply p.du_ne hx
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [← sum_coord_axis v]
  simp [map_sum,map_smul,he]

structure ChartAt (x : Ambient) (j : Fin 3) (e : OpenPartialHomeomorph Ambient Ambient) : Prop where
  same : ⇑e = p.coordinates j
  mem : x ∈ e.source
  inside : e.source ⊆ p.regularSet j
  forward : ContDiffOn ℝ 3 e e.source
  backward : ContDiffOn ℝ 3 e.symm e.target

theorem chart_at (hx : x ∈ M.Ω) : ∃ j e, p.ChartAt x j e := by
  obtain ⟨j,hj⟩ := p.index hx
  have hi : Function.Injective (fderiv ℝ (p.coordinates j) x) := by
    rw [p.coordinates_deriv j hx]
    exact (show Function.LeftInverse (recover (fderiv ℝ p.u x) j) (replace (fderiv ℝ p.u x) j)
      from recover_replace hj.2).injective
  obtain ⟨e,he,hm,hs,hf,hb⟩ := smoothLocalInverse_of_injective (p.open_regularSet j) hj
    ((p.coordinates_smooth j).mono (fun _ hy => hy.1)) (by norm_num) hi
  exact ⟨j,e,he,hm,hs,hf,hb⟩

end Phase
end Curvature.Initial.Double
