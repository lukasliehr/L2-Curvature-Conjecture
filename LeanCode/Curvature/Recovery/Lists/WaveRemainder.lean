import Curvature.Connection.Curl.SpatialWave
import Curvature.Recovery.Lists.Coefficients

/-!
# The differentiated wave remainder

Lemma `st:fd171-1:wave-remainder`. The remainder `𝒯_l` of the wave equation for `A_l` is the sum of
a part with the factor two and a part with unit factors. They have 143 and 612 signed products from
the divergence table. The cubic part of the current contributes 512 of them, and the matrices `Π`
and `U`, which are quadratic in a vacuum Coulomb frame, contribute 208.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD sign evm)
open Connection.Family CurlClasses

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The terms of `𝒯_l` with a factor two. -/
def remainderTwice (l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  -(E.a l • matD E.T (E.A 0)) - ∑ m : Fin 3, E.q m l • matD E.T (E.A m.succ) -
    ∑ j : Fin 3, E.k j l • matD (E.d j) (E.A 0) + ⁅E.A 0,matD E.T (E.A l.succ)⁆ +
    ∑ i, sign i • ⁅E.A i,∑ m, E.A i m l.succ • E.A m⁆

/-- The terms of `𝒯_l` with unit factors. The time slot of `(T A₀)^λ_l A_λ` is `(T a_l) A₀`. -/
def remainderOnce (l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  ⁅matD E.T (E.A 0),E.A l.succ⁆ - ⁅E.A 0,matD (E.d l) (E.A 0)⁆ -
    (E.T (E.a l) • E.A 0 + ∑ m : Fin 3, E.T (E.q m l) • E.A m.succ) - ⁅E.P,E.A l.succ⁆ +
    ∑ m, (E.P - E.square) m l.succ • E.A m - ∑ i, sign i • ⁅E.A i,∑ m, E.A l.succ m i • E.A m⁆ -
    ∑ i, sign i • ⁅E.A i,⁅E.A i,E.A l.succ⁆⁆

theorem waveRemainder_split (l : Fin 3) :
    E.waveRemainder l = (2:ℝ) • remainderTwice E l + remainderOnce E l := by
  have h : ∑ m, matD E.T (E.A 0) m l.succ • E.A m =
      E.T (E.a l) • E.A 0 + ∑ m : Fin 3, E.T (E.q m l) • E.A m.succ := by
    rw [Fin.sum_univ_succ]
    refine congrArg (· + _) ?_
    change E.T (E.A 0 0 l.succ) • E.A 0 = _
    rw [E.entry_0i]
  rw [FrameAlgebra.waveRemainder,h,FrameAlgebra.cubic,remainderTwice,remainderOnce]
  simp only [smul_add,smul_sub,smul_neg,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
  abel

variable {E}

theorem sign_unitMat {S : Family} {N : ℕ} {U : Matrix (Fin 4) (Fin 4) B} (h : UnitMat E S N U)
    (i : Fin 4) : UnitMat E S N (sign i • U) := by
  refine h.scale ?_
  rw [sign]
  split <;> simp

theorem remainderTwice_unitMat (l : Fin 3) : UnitMat E divergence 143 (remainderTwice E l) :=
  (((((((a_list E l).scalar (time_mat E).T).neg).sub
    (UnitMat.sum fun m => (q_list E m l).scalar (space_mat E m).T)).sub
    (UnitMat.sum fun j => (k_list E j l).scalar ((time_mat E).d j))).add
    ((time_mat E).lie (space_mat E l).T)).add
    (UnitMat.sum fun i => sign_unitMat ((conn_mat E i).lie
      (UnitMat.sum fun m => (conn_mat E i m l.succ).scalar (conn_mat E m))) i)).into divergence 143

theorem remainderOnce_unitMat (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (l : Fin 3) :
    UnitMat E divergence 612 (remainderOnce E l) :=
  (((((((time_mat E).T.lie (space_mat E l)).sub ((time_mat E).lie ((time_mat E).d l))).sub
    (((a_list E l).T.scalar (time_mat E)).add
      (UnitMat.sum fun m => (q_list E m l).T.scalar (space_mat E m)))).sub
    ((P_unitMat hc hm).lie (space_mat E l))).add
    (UnitMat.sum fun m => (U_unitMat hc hm m l.succ).scalar (conn_mat E m))).sub
    (UnitMat.sum fun i => sign_unitMat ((conn_mat E i).lie
      (UnitMat.sum fun m => (conn_mat E l.succ m i).scalar (conn_mat E m))) i)).sub
    (UnitMat.sum fun i => sign_unitMat ((conn_mat E i).lie
      ((conn_mat E i).lie (space_mat E l))) i) |>.into divergence 612

theorem waveRemainder_list (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (l : Fin 3)
    (α β : Fin 4) : Listed (E.family divergence) 755 2 (E.waveRemainder l α β) := by
  rw [waveRemainder_split]
  exact ((remainderTwice_unitMat l).scale (by norm_num) α β).add
    ((remainderOnce_unitMat hc hm l α β).mono subset_rfl le_rfl one_le_two)

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- **Lemma** `st:fd171-1:wave-remainder`. In a Ricci flat maximal setting with a Coulomb frame,
the remainder `𝒯_l` of Proposition `st:connection:Ai` has at most 755 products from the divergence
table in each entry, with coefficients of modulus at most two. -/
theorem wave_remainder_lists (hv : C.metric.Vacuum) (hc : C.Coulomb) (l : Fin 3) :
    MatrixLists (C.family divergence) 755 2 (C.waveRemainder l) := by
  simpa only [C.evm_waveRemainder] using matrixLists_of_algebra C
    (waveRemainder_list (C.algebra_coulomb hc) (C.algebra_vacuum hv).momentum l)

end Setting

end Curvature.Recovery
