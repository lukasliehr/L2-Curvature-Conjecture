import Curvature.Initial.Rectangular.Edge

/-!
# Contracting the difference rectangle

For Lemma 62.12 (`st:initial-dd:near-supply:series`) approach each
boundary point from the same interior scaling. Only the stated line
derivatives enter the resulting chain rules.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.Rectangular

open FIO (X)
set_option maxHeartbeats 480000

def point (r y z : ℝ) : Point :=
  (r,y • Sobolev.axis 0 + z • Sobolev.axis 1)

theorem point_eq (u : Point) : point u.1 (u.2 0) (u.2 1) = u := by
  refine Prod.ext rfl ?_
  simpa only [point,Fin.sum_univ_two] using Sobolev.sum_coord_axis u.2

theorem point_sq (r y z : ℝ) : ‖(point r y z).2‖ ^ 2 = y^2 + z^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [point,Sobolev.axis]

def shrink (l L t : ℝ) (u : Point) : Point :=
  ((1-t)*(l+L/2) + t*u.1, t • u.2)

variable {l L R A t : ℝ} {u : Point} {f g : Point → ℂ}

theorem shrink_mem (hL : 0 < L) (hR : 0 < R) (hu : u ∈ box l L R) (ht : t ∈ Ioo (0:ℝ) 1) :
    shrink l L t u ∈ region l L R := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hu
  constructor
  · change l < (1-t)*(l+L/2) + t*u.1 ∧ (1-t)*(l+L/2) + t*u.1 < l+L
    constructor
    · nlinarith only [mul_pos (sub_pos.mpr ht.2) hL,mul_le_mul_of_nonneg_left h₁ ht.1.le]
    · nlinarith only [mul_pos (sub_pos.mpr ht.2) hL,mul_le_mul_of_nonneg_left h₂ ht.1.le]
  · change t • u.2 ∈ ball (0:Plane) R
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp h₃) ht.1.le).trans_lt
      (mul_lt_of_lt_one_left hR ht.2)

theorem region_subset : region l L R ⊆ box l L R :=
  prod_mono Ioo_subset_Icc_self ball_subset_closedBall

theorem shrink_limit (hL : 0 < L) (hR : 0 < R)
    (hu : u ∈ box l L R) (hf : Controlled l L R A f) :
    Tendsto (fun t => f (shrink l L t u)) (𝓝[<] (1:ℝ)) (𝓝 (f u)) := by
  have hc : Continuous (fun t => shrink l L t u) := by unfold shrink; fun_prop
  have he : shrink l L 1 u = u := by simp [shrink]
  apply (hf.continuous _ hu).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [he] using (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
    exact region_subset (shrink_mem hL hR hu ⟨ht',ht⟩)

theorem Partial.line {i : Fin 3} (h : Partial l L R i f g)
    {c : ℝ} {v : ℝ → Point} (hv : ∀ s, v s = u + (s-c) • axis i)
    (hu : shrink l L t u ∈ region l L R) :
    HasDerivAt (fun s => f (shrink l L t (v s))) (t • g (shrink l L t u)) c := by
  have hd : HasDerivAt (fun s => t*(s-c)) t c := by
    simpa using ((hasDerivAt_id' c).sub_const c).const_mul t
  have hh := (h _ hu).scomp_of_eq c hd (by simp)
  have he (s : ℝ) : shrink l L t (v s) = shrink l L t u + (t*(s-c)) • axis i := by
    rw [hv]
    ext
    · simp [shrink]; ring
    · simp [shrink,smul_add,mul_smul]
  simp_rw [he]
  exact hh

theorem radial {r y z : ℝ} (h : Partial l L R 0 f g)
    (hu : shrink l L t (point r y z) ∈ region l L R) :
    HasDerivAt (fun s => f (shrink l L t (point s y z)))
      (t • g (shrink l L t (point r y z))) r := by
  refine h.line (fun s => ?_) hu
  simp [point,axis,Prod.mk_add_mk]

theorem first {r y z : ℝ} (h : Partial l L R 1 f g)
    (hu : shrink l L t (point r y z) ∈ region l L R) :
    HasDerivAt (fun s => f (shrink l L t (point r s z)))
      (t • g (shrink l L t (point r y z))) y := by
  refine h.line (fun s => ?_) hu
  apply Prod.ext
  · simp [point,axis]
  · change s • Sobolev.axis 0 + z • Sobolev.axis 1 =
      y • Sobolev.axis 0 + z • Sobolev.axis 1 + (s-y) • Sobolev.axis 0
    module

theorem second {r y z : ℝ} (h : Partial l L R 2 f g)
    (hu : shrink l L t (point r y z) ∈ region l L R) :
    HasDerivAt (fun s => f (shrink l L t (point r y s)))
      (t • g (shrink l L t (point r y z))) z := by
  refine h.line (fun s => ?_) hu
  apply Prod.ext
  · simp [point,axis]
  · change y • Sobolev.axis 0 + s • Sobolev.axis 1 =
      y • Sobolev.axis 0 + z • Sobolev.axis 1 + (s-z) • Sobolev.axis 1
    module

end Curvature.Initial.Rectangular
