import Curvature.Alignment.MatrixRoots.Differential
import Curvature.Angular.Sphere
import Curvature.Parabolic.GraphSetting.Coordinates

/-!
# Scalar profiles of a prepared phase

Definition 66.1(7), `st:initial-bounds:setting`. Use the real symmetric
subspace with the Frobenius norm. The four factors are joined by
orthogonal sums. The profile and its open neighbourhood precede the
geometric input. The index one condition is imposed at every direction.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Bounds
open Einstein (Sym symmetric)
open Angular (Sphere Space)
open Alignment.MatrixRoots (interval cone isOpen_cone density density_smooth includeL)
set_option synthInstance.maxSize 2048

abbrev State := WithLp 2 (WithLp 2 (Space × Sym 3) × WithLp 2 (ℝ × Space))

namespace State

def coords : State ≃L[ℝ] (Space × Sym 3) × (ℝ × Space) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).prodCongr
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))

def pack (ζ : Space) (G : Sym 3) (t : ℝ) (v : Space) : State :=
  coords.symm ((ζ,G),(t,v))

theorem norm_sq (z : State) :
    ‖z‖^2 = (‖z.fst.fst‖^2 + ‖z.fst.snd.val‖^2) + (z.snd.fst^2 + ‖z.snd.snd‖^2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
  rfl

def B : Set State := coords ⁻¹'
  ((closedBall 0 1 ×ˢ interval 3 (1/2) 2) ×ˢ (Icc (1/2) (3/2) ×ˢ closedBall 0 2))

theorem mem {z : State} :
    z ∈ B ↔ (‖z.fst.fst‖ ≤ 1 ∧ z.fst.snd ∈ interval 3 (1/2) 2) ∧
      (z.snd.fst ∈ Icc (1/2) (3/2) ∧ ‖z.snd.snd‖ ≤ 2) := by
  rw [← mem_closedBall_zero_iff,← mem_closedBall_zero_iff]
  rfl

theorem compact : IsCompact B :=
  coords.toHomeomorph.isCompact_preimage.mpr
    (((isCompact_closedBall _ _).prod (Alignment.MatrixRoots.compact 3 (by norm_num)
      (by norm_num))).prod (isCompact_Icc.prod (isCompact_closedBall _ _)))

private theorem convex_interval : Convex ℝ (interval 3 (1/2) 2) := by
  intro G hG H hH a b ha hb he v
  have hc := (convex_Icc ((1/2:ℝ)*‖v‖^2) (2*‖v‖^2)) (hG v) (hH v) ha hb he
  rw [Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul]
  exact hc

theorem convex : Convex ℝ B :=
  (((convex_closedBall _ _).prod convex_interval).prod
    ((convex_Icc _ _).prod (convex_closedBall _ _))).linear_preimage coords.toLinearEquiv.toLinearMap

def flat (w : Sphere) := pack w.val (symmetric 1 Matrix.isSymm_one) 1 w.val

theorem flat_mem (w : Sphere) : flat w ∈ B := by
  rw [mem]
  have hw : ‖w.val‖ = 1 := norm_eq_of_mem_sphere w
  refine ⟨⟨hw.le,?_⟩,⟨by change (1:ℝ) ∈ Icc (1/2) (3/2); norm_num,hw.le.trans (by norm_num)⟩⟩
  intro v
  change 1/2 * ‖v‖^2 ≤ v.ofLp ⬝ᵥ (1 : Einstein.Mat 3) *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ (1 : Einstein.Mat 3) *ᵥ v.ofLp ≤ 2 * ‖v‖^2
  rw [← Parabolic.Graph.form_dot,Parabolic.Graph.form_one,real_inner_self_eq_norm_sq]
  constructor <;> linarith [sq_nonneg ‖v‖]

def U : Set State := {z | z.fst.snd ∈ cone 3 ∧ 0 < z.snd.fst}

theorem isOpen_U : IsOpen U :=
  ((isOpen_cone 3).preimage (continuous_snd.comp (continuous_fst.comp coords.continuous))).inter
    (isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp coords.continuous)))

theorem subset_U : B ⊆ U := by
  intro z hz
  obtain ⟨⟨_,hG⟩,⟨ht,_⟩⟩ := mem.mp hz
  exact ⟨Alignment.MatrixRoots.subset_cone _ (by norm_num) hG,lt_of_lt_of_le (by norm_num) ht.1⟩

def lapse (z : State) := z.snd.fst
def c (z : State) := (lapse z)⁻¹
def N (j : Fin 3) (z : State) := z.snd.snd j
def q (j : Fin 3) (z : State) := c z * euclideanOperator z.fst.snd.val z.snd.snd j
def rho (z : State) := (density z.fst.snd)⁻¹
def r (j : Fin 3) (z : State) := q j z - z.fst.fst j

theorem lapse_smooth : ContDiff ℝ ∞ lapse := coords.contDiff.snd.fst

theorem c_smooth : ContDiffOn ℝ ∞ c U :=
  lapse_smooth.contDiffOn.inv fun _ h => h.2.ne'

theorem N_smooth (j : Fin 3) : ContDiff ℝ ∞ (N j) :=
  (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp coords.contDiff.snd.snd

theorem q_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (q j) U := by
  have he (z : State) : euclideanOperator z.fst.snd.val z.snd.snd j =
      ∑ k, z.fst.snd.val j k * N k z := rfl
  unfold q
  simp_rw [he]
  refine c_smooth.mul (ContDiffOn.sum fun k _ => ?_)
  exact ((((RicciCoordinates.coord j k).contDiff.comp (includeL 3).contDiff).comp
    coords.contDiff.fst.snd).mul (N_smooth k)).contDiffOn

theorem rho_smooth : ContDiffOn ℝ ∞ rho U :=
  ((density_smooth 3).comp coords.contDiff.fst.snd.contDiffOn
    (show MapsTo (fun z : State => z.fst.snd) U (cone 3) from fun _ h => h.1)).inv
    fun z h => (Real.sqrt_pos.mpr (show z.fst.snd.val.PosDef from h.1).det_pos).ne'

end State

structure Profile (e : Fin 2) (P : State → ℝ) : Prop where
  smooth : ∃ U, IsOpen U ∧ State.B ⊆ U ∧ ContDiffOn ℝ ∞ P U
  zero : e = 1 → ∀ w, P (State.flat w) = 0

def V (ε : ℝ) (e : Fin 2) := ε ^ e.val

namespace Profile
open State

theorem mul {P Q : State → ℝ} {e f : Fin 2} (hp : Profile e P) (hq : Profile f Q) :
    Profile (max e f) (P * Q) := by
  obtain ⟨U,hU,hs,h⟩ := hp.smooth
  obtain ⟨W,hW,ht,k⟩ := hq.smooth
  refine ⟨⟨U ∩ W,hU.inter hW,subset_inter hs ht,
    (h.mono inter_subset_left).mul (k.mono inter_subset_right)⟩,?_⟩
  intro he w
  rw [Pi.mul_apply]
  rcases max_choice e f with hh|hh
  · rw [hp.zero (hh.symm.trans he),zero_mul]
  · rw [hq.zero (hh.symm.trans he),mul_zero]

theorem plain {P : State → ℝ} (h : ContDiffOn ℝ ∞ P U) : Profile 0 P :=
  ⟨⟨U,isOpen_U,subset_U,h⟩,fun he => (zero_ne_one he).elim⟩

theorem one : Profile 0 (fun _ => 1) := plain contDiffOn_const
theorem lapse : Profile 0 State.lapse := plain lapse_smooth.contDiffOn
theorem inverse : Profile 0 c := plain c_smooth
theorem normal (j : Fin 3) : Profile 0 (N j) := plain (N_smooth j).contDiffOn
theorem derivative (j : Fin 3) : Profile 0 (q j) := plain (q_smooth j)
theorem density : Profile 0 rho := plain rho_smooth

theorem c_error : Profile 1 (fun z => c z - 1) :=
  ⟨⟨U,isOpen_U,subset_U,c_smooth.sub contDiffOn_const⟩,
    fun _ _ => by change (1:ℝ)⁻¹ - 1 = 0; simp⟩

theorem r_error (j : Fin 3) : Profile 1 (r j) := by
  refine ⟨⟨U,isOpen_U,subset_U,(q_smooth j).sub
    (((EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp coords.contDiff.fst.fst).contDiffOn)⟩,
    fun _ w => ?_⟩
  change (1:ℝ)⁻¹ * euclideanOperator 1 w.val j - w.val j = 0
  rw [euclideanOperator_one,inv_one,one_mul,sub_self]

end Profile
end Curvature.Initial.Bounds
