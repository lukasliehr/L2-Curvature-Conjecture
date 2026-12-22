import Curvature.Initial.Cap.Outer.Fields
import Curvature.Initial.Cap.Outer.Composition

/-!
# Safe segments for the cap coefficient map

Lemma `st:fd096-3:outer-integrals`. The two endpoints need only
share a ball of radius one quarter around the same unit covector.
The whole segment then avoids zero, including the case of a frozen
metric other than the identity.
-/

open Filter Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Cap.Outer
open RicciCoordinates (Mat form)
open Parabolic.Graph (form_dot form_one)
open Angular (Sphere)
open EntireGraph (Comparable)

def admissible : Set (Mat 3) := {M | M.IsSymm ∧ Comparable M}

theorem admissible_one : (1:Mat 3) ∈ admissible := by
  refine ⟨Matrix.isSymm_one,fun v => ?_⟩
  rw [form_one,real_inner_self_eq_norm_sq]
  constructor <;> linarith [sq_nonneg ‖v‖]

theorem admissible_pos {M : Mat 3} (h : M ∈ admissible) : M.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr h.1)
  intro x hx
  let v : X := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun he => hx (congrArg WithLp.ofLp he)
  rw [star_trivial]
  exact (mul_pos (by norm_num : (0:ℝ) < 1/2) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
    ((h.2 v).1.trans_eq (form_dot M v))

theorem admissible_norm {M : Mat 3} (h : M ∈ admissible) : ‖M‖ ≤ 4 := by
  have hb (v : X) := h.2 v
  simp_rw [form_dot] at hb
  refine (MatrixBounds.elliptic h.1 (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) ≤ 2) hb).1.trans ?_
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem closed_admissible : IsClosed admissible := by
  have hs : IsClosed {M : Mat 3 | M.IsSymm} := isClosed_eq continuous_id.matrix_transpose continuous_id
  refine hs.inter (s₂ := {M | Comparable M}) ?_
  unfold Comparable
  rw [setOf_forall]
  refine isClosed_iInter fun v => ?_
  have hc : Continuous (fun M : Mat 3 => form M v v) := by
    simp_rw [form_dot]
    exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem convex_admissible : Convex ℝ admissible := by
  intro M hM N hN a b ha hb he
  refine ⟨(hM.1.smul a).add (hN.1.smul b),fun v => ?_⟩
  have hm := hM.2 v
  have hn := hN.2 v
  rw [form_dot,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    dotProduct_smul,← form_dot,← form_dot]
  exact (convex_Icc ((1/2:ℝ)*‖v‖^2) (2*‖v‖^2)) hm hn ha hb he

namespace State
set_option synthInstance.maxSize 2048

def K : Set State := {z | G z ∈ admissible ∧ 3/4 ≤ ‖p z‖}

theorem closed_K : IsClosed K :=
  (closed_admissible.preimage G_smooth.continuous).inter
    (isClosed_le continuous_const p_smooth.continuous.norm)

theorem subset_U : K ⊆ U := by
  intro z hz
  exact mem_U (admissible_pos hz.1) (norm_pos_iff.mp
    ((by norm_num : (0:ℝ) < 3/4).trans_le hz.2))

theorem segment_in {x y : State} {w : Sphere}
    (hx : G x ∈ admissible) (hy : G y ∈ admissible)
    (hp : ‖p x - w.val‖ ≤ 1/4) (hq : p y = w.val) :
    segment ℝ x y ⊆ K := by
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  have hm : p x ∈ closedBall w.val (1/4) := mem_closedBall.mpr (by rwa [dist_eq_norm])
  have hn : p y ∈ closedBall w.val (1/4) := by rw [hq]; exact mem_closedBall_self (by norm_num)
  refine ⟨convex_admissible hx hy ha hb hab,?_⟩
  have he : p (a • x + b • y) ∈ closedBall w.val (1/4) :=
    (convex_closedBall _ _) hm hn ha hb hab
  rw [mem_closedBall,dist_comm,dist_eq_norm] at he
  linarith [norm_sub_norm_le w.val (p (a • x + b • y)),norm_eq_of_mem_sphere w]

end State
end Curvature.Initial.Cap.Outer
