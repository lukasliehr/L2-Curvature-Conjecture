import Curvature.Initial.OverlapCoefficients.State

/-!
# One threshold for all shell coefficient bounds

Only the zeroth jet of the five matrix inputs determines the smallness
condition. In particular it involves no order indexing the conclusion.
-/

open Filter Set Matrix Metric
open scoped Matrix.Norms.Frobenius ContDiff Real Topology ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Curvature.Graph (JetBound)
open Parabolic.Graph
open RicciCoordinates (Mat form)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open SpatialRemainders (Source)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {S : Setup c} {p : Parameters S}

def initial (p : Parameters S) := (Sample.error p 0).uniform.choose

theorem initial_one (p : Parameters S) : 1 ≤ initial p :=
  (Sample.error p 0).uniform.choose_spec.1

def threshold (p : Parameters S) := min 1 (1/(4 * initial p))

theorem threshold_mem (p : Parameters S) : threshold p ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min zero_lt_one (by have := initial_one p; positivity),min_le_left ..⟩

abbrev Test (p : Parameters S) := {s : Sample p // s.η ≤ threshold p}

theorem flat_good (u : Plane) (hu : ‖u‖ ≤ 1/2) :
    pack (flat u) ∈ Coefficient.compactSet 1 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    rw [G_pack (s := flat u) Matrix.isSymm_one]
    change form 1 v v ∈ _
    rw [form_one,real_inner_self_eq_norm_sq]
    exact ⟨by linarith [sq_nonneg ‖v‖],by linarith [sq_nonneg ‖v‖]⟩
  · intro i
    rw [D_pack (s := flat u) (fun _ => Matrix.isSymm_zero)]
    change ‖(0 : Mat 3)‖ ≤ 1
    simp
  · rw [K_pack (s := flat u) Matrix.isSymm_zero]
    change ‖(0 : Mat 3)‖ ≤ 1
    simp
  · exact hu.trans (by norm_num)

theorem close_good {u : Plane} {s : Coefficient.Input} (hu : ‖u‖ ≤ 1/2)
    (hs : Coefficient.P s = u) (he : ‖s - pack (flat u)‖ ≤ 1/4) :
    s ∈ Coefficient.compactSet 1 1 := by
  have hd : ∀ i, ‖Coefficient.D s i‖ ≤ 1/4 := by
    intro i
    have h₀ : ‖Coefficient.D (s - pack (flat u)) i‖ ≤ ‖s - pack (flat u)‖ := by
      rw [Coefficient.input_norm]
      exact ((Finset.single_le_sum (f := fun j => ‖Coefficient.D (s - pack (flat u)) j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (norm_nonneg _))
    have hz : Coefficient.D (pack (flat u)) i = 0 := by
      rw [D_pack (s := flat u) (fun _ => Matrix.isSymm_zero)]
      rfl
    simp only [Coefficient.D,map_sub] at h₀ hz
    rw [hz,sub_zero] at h₀
    exact h₀.trans he
  rw [Coefficient.input_norm,map_sub,map_sub,G_pack (s := flat u) Matrix.isSymm_one,
    K_pack (s := flat u) Matrix.isSymm_zero] at he
  change _ + (‖Coefficient.G s - 1‖ + ‖Coefficient.K s - 0‖) + _ ≤ _ at he
  rw [sub_zero] at he
  have hb : ‖Coefficient.G s - 1‖ + ‖Coefficient.K s‖ ≤ 1/4 :=
    ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans he
  refine ⟨?_,fun i => (hd i).trans (by norm_num),
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hb).trans (by norm_num),hs ▸ hu.trans (by norm_num)⟩
  intro v
  have hg := (opNorm_le_frobenius _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hb)
  have hh := (form_bound (Coefficient.G s - 1) v v).trans
    (mul_le_mul_of_nonneg_right hg (mul_self_nonneg ‖v‖))
  rw [form_sub,form_one,real_inner_self_eq_norm_sq,← sq] at hh
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]

namespace Test
variable (t : Test p)

theorem near : ‖t.val.joint t.val.base - t.val.background t.val.base‖ ≤ 1/4 := by
  have hh := (Sample.error p 0).uniform.choose_spec.2 t.val 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at hh
  refine hh.trans ?_
  have hi := initial_one p
  have he := (le_div_iff₀ (show 0 < 4 * initial p by positivity)).mp
    (t.property.trans (min_le_right ..))
  change initial p * t.val.η ≤ _
  linarith only [he]

theorem good : t.val.joint t.val.base ∈ Coefficient.compactSet 1 1 :=
  close_good t.val.slope rfl (near t)

theorem flat_mem : t.val.background t.val.base ∈ Coefficient.compactSet 1 1 :=
  flat_good _ t.val.slope

theorem elliptic : Parabolic.Interior.Elliptic (A (t.val.field t.val.base) t.val.z) := by
  let s := t.val
  let G := s.field s.base (position s.z)
  let u := s.z.2.2
  have hp : G.PosDef := Local.rotate_positive s.orthogonal_at s.d.positive _
  have hs := gamma_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian) u
  have hG : Coefficient.G (s.joint s.base) = G :=
    G_pack (s := state (s.field s.base) (s.second s.base) s.z)
      (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian)
  have he (v : Plane) : form (gamma G u) v v ∈ Icc ((1/2:ℝ)*‖v‖^2) (2*‖v‖^2) := by
    have hb := (good t).1 (lift u v)
    rw [hG] at hb
    have hu : ‖u‖^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) s.slope 2
    have hh := (lift_upper u v).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hu) (sq_nonneg _))
    rw [gamma_form]
    constructor
    · refine le_trans ?_ hb.1
      rw [lift_norm_sq]
      linarith [sq_nonneg ‖v‖,sq_nonneg ⟪u,v⟫]
    · exact hb.2.trans (by linarith [sq_nonneg ‖v‖])
  refine ⟨hs.inv,fun v => ?_⟩
  have hh := (positive_matrix_bounds hs (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) ≤ 2) (fun y => by rw [← form_dot]; exact he y)).2.2 v
  rw [← form_dot] at hh
  norm_num at hh
  exact hh

end Test

end Curvature.Initial.OverlapCoefficients
