import Curvature.Recovery.Lists.Coefficients

/-!
# Wave terms outside the exterior derivative

Lemma `st:fd171-1:wave-products`. The matrix product formula with a fixed internal index turns the
derivative of `[A_m,e_m A_l]` into generators of the first type of `𝒫`, since the index pairs of
both factors are fixed during the sum over `m`. For each `m` and each internal index, the
commutator `[e_j A_m,e_l A_m]` is one generator of the third type.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD matD_apply matrix D evm)
open Connection.Family CurlClasses

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B) (j l : Fin 3)

/-- The matrix `N⁽¹⁾_jl` without its factor one half. -/
def waveRest : Matrix (Fin 4) (Fin 4) B :=
  ∑ p, bracketCoeff E j l p • matD (E.d p) (E.P - matD E.T (E.A 0)) +
    ∑ m : Fin 3, ⁅E.A m.succ,∑ p, bracketCoeff E j l p • matD (E.d p) (E.A m.succ)⁆

/-- The matrix `P⁽¹⁾_jl` in a frame algebra. -/
def wavePrincipal : Matrix (Fin 4) (Fin 4) B :=
  -(2:ℝ) • matD (E.d j) (∑ m : Fin 3, ⁅E.A m.succ,matD (E.d m) (E.A l.succ)⁆) +
    ∑ m : Fin 3, ⁅matD (E.d j) (E.A m.succ),matD (E.d l) (E.A m.succ)⁆ +
    (2:ℝ) • matD (E.d j) (∑ m : Fin 3, ∑ p : Fin 3, E.r m p l • matD (E.d m) (E.A p.succ))

variable {E} in
theorem waveRest_unitMat (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) :
    UnitMat E source 294 (waveRest E j l) :=
  ((UnitMat.sum fun p => (bracket_list E j l p).scalar
      (((dP_unitMat hc hm p).sub ((time_mat E).T.d p)))).add
    (UnitMat.sum fun m => (space_mat E m).lie
      (UnitMat.sum fun p => (bracket_list E j l p).scalar ((space_mat E m).d p)))) |>.congr
    (by rw [waveRest]; simp only [map_sub]) |>.into source 294

/-- The derivative of the contracted commutator, with the internal index outside. -/
theorem d_contracted_comm (α β : Fin 4) :
    matD (E.d j) (∑ m : Fin 3, ⁅E.A m.succ,matD (E.d m) (E.A l.succ)⁆) α β =
      ∑ γ, (nullFirst E α γ γ β j l - nullFirst E γ β α γ j l) := by
  have h : (∑ m : Fin 3, ⁅E.A m.succ,matD (E.d m) (E.A l.succ)⁆) α β =
      ∑ γ, (∑ m : Fin 3, E.A m.succ α γ * E.d m (E.A l.succ γ β) -
        ∑ m : Fin 3, E.A m.succ γ β * E.d m (E.A l.succ α γ)) := by
    simp only [Matrix.sum_apply,Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,matD_apply,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm,Finset.sum_comm (f := fun m γ => E.d m (E.A l.succ α γ) * E.A m.succ γ β)]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun m _ =>
      mul_comm _ _)
  rw [matD_apply,h,map_sum]
  exact Finset.sum_congr rfl fun γ _ => map_sub _ _ _

theorem comm_derivatives (α β : Fin 4) :
    (∑ m : Fin 3, ⁅matD (E.d j) (E.A m.succ),matD (E.d l) (E.A m.succ)⁆) α β =
      ∑ m : Fin 3, ∑ γ, nullThird E α γ γ β j l m m := by
  simp only [Matrix.sum_apply,Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,matD_apply,
    ← Finset.sum_sub_distrib,nullThird]

theorem d_rotation (α β : Fin 4) :
    matD (E.d j) (∑ m : Fin 3, ∑ p : Fin 3, E.r m p l • matD (E.d m) (E.A p.succ)) α β =
      ∑ p : Fin 3, nullFirst E p.succ l.succ α β j p := by
  rw [Finset.sum_comm,map_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [matD_apply,Matrix.sum_apply]
  rfl

theorem wavePrincipal_list (α β : Fin 4) :
    Listed (nullSet E) 23 2 (wavePrincipal E j l α β) := by
  have h : wavePrincipal E j l α β =
      -(2:ℝ) • ∑ γ, (nullFirst E α γ γ β j l - nullFirst E γ β α γ j l) +
        ∑ m : Fin 3, ∑ γ, nullThird E α γ γ β j l m m +
        (2:ℝ) • ∑ p : Fin 3, nullFirst E p.succ l.succ α β j p := by
    rw [wavePrincipal,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
      d_contracted_comm,comm_derivatives,d_rotation]
  rw [h]
  have h₁ : Listed (nullSet E) (4 * 2) 2
      (-(2:ℝ) • ∑ γ, (nullFirst E α γ γ β j l - nullFirst E γ β α γ j l)) :=
    (Listed.sum_fin fun γ => (null_first E α γ γ β j l).sub (null_first E γ β α γ j l)).smul _
      (by norm_num)
  have h₂ : Listed (nullSet E) (3 * (4 * 1)) 2 (∑ m : Fin 3, ∑ γ, nullThird E α γ γ β j l m m) :=
    (Listed.sum_fin fun m => Listed.sum_fin fun γ => null_third E α γ γ β j l m m).mono
      subset_rfl le_rfl one_le_two
  have h₃ : Listed (nullSet E) (3 * 1) 2 ((2:ℝ) • ∑ p : Fin 3, nullFirst E p.succ l.succ α β j p) :=
    (Listed.sum_fin fun p => null_first E p.succ l.succ α β j p).smul _ (by norm_num)
  exact (h₁.add h₂).add h₃

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) (j l : Fin 3)

/-- The matrix `N⁽¹⁾_jl = ½ C_jl^p e_p (Π - T A₀) + ½ [A_m,C_jl^p e_p A_m]`. -/
def waveSource (p : M) : Mat :=
  (1/2:ℝ) • ∑ i : Fin 3, spatialBracket C j l i p •
      matrix (D I (C.e i.succ)) (fun q => C.Pi q - matrix C.T (C.A 0) q) p +
    (1/2:ℝ) • ∑ m : Fin 3, Connection.comm (C.A m.succ p)
      (∑ i : Fin 3, spatialBracket C j l i p • matrix (D I (C.e i.succ)) (C.A m.succ) p)

/-- The matrix `P⁽¹⁾_jl = -2 e_j [A_m,e_m A_l] + [e_j A_m,e_l A_m] + 2 e_j (r_m^p_l e_m A_p)`. -/
def waveNull (p : M) : Mat :=
  -(2:ℝ) • matrix (D I (C.e j.succ)) (fun q => ∑ m : Fin 3, Connection.comm (C.A m.succ q)
      (matrix (D I (C.e m.succ)) (C.A l.succ) q)) p +
    ∑ m : Fin 3, Connection.comm (matrix (D I (C.e j.succ)) (C.A m.succ) p)
      (matrix (D I (C.e l.succ)) (C.A m.succ) p) +
    (2:ℝ) • matrix (D I (C.e j.succ)) (fun q => ∑ m : Fin 3, ∑ i : Fin 3,
      C.r m q i l • matrix (D I (C.e m.succ)) (C.A i.succ) q) p

theorem evm_waveRest (p : M) :
    evm I p ((1/2:ℝ) • waveRest C.algebra j l) = waveSource C j l p := by
  have h (i : Fin 3) : evm I p (matD (C.algebra.d i) (C.algebra.P - matD C.algebra.T
      (C.algebra.A 0))) =
        matrix (D I (C.e i.succ)) (fun q => C.Pi q - matrix C.T (C.A 0) q) p := by
    rw [C.evm_d]
    simp only [frame_ev]
  rw [waveRest,smul_add,map_add,map_smul,map_smul,map_sum,map_sum,waveSource]
  simp only [Connection.evm_smul,h,ev_bracketCoeff]
  simp only [frame_ev,ev_bracketCoeff]

theorem evm_wavePrincipal (p : M) : evm I p (wavePrincipal C.algebra j l) = waveNull C j l p := by
  rw [wavePrincipal,map_add,map_add,map_smul,map_smul,C.evm_d,C.evm_d,waveNull]
  simp only [frame_ev]

/-- **Lemma** `st:fd171-1:wave-products`. In a Ricci flat maximal setting with a Coulomb frame,
the matrix `N⁽¹⁾_jl` has at most 294 products from the non-divergence table with coefficients of
modulus at most one, and `P⁽¹⁾_jl` has at most 23 generators from `𝒫` with bound two. -/
theorem wave_products (hv : C.metric.Vacuum) (hc : C.Coulomb) :
    MatrixLists (C.family source) 294 1 (waveSource C j l) ∧
      MatrixLists (nullProducts C) 23 2 (waveNull C j l) := by
  constructor
  · have h := matrixLists_of_algebra C (U := (1/2:ℝ) • waveRest C.algebra j l) (b := 1)
      ((waveRest_unitMat j l (C.algebra_coulomb hc) (C.algebra_vacuum hv).momentum).scale
        (by norm_num [abs_of_pos]))
    simpa only [evm_waveRest] using h
  · simpa only [evm_wavePrincipal] using
      nullMatrix_of_algebra C (wavePrincipal_list C.algebra j l)

end Setting

end Curvature.Recovery
