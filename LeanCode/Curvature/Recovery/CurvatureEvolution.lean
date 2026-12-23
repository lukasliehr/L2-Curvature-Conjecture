import Curvature.Connection.Equations.YangMills
import Curvature.Geometry.DifferentialBianchi.Ambient
import Curvature.Recovery.Setting.Bounds

/-!
# The normal derivative of the curvature

`st:remainder-flux:Bianchi-T`. In the adapted frame the components of the covariant derivative of
the curvature are the frame derivatives of the matrices `F_{νκ}` plus terms linear in the connection
and in the curvature. The contracted Bianchi identity of a Ricci flat metric gives `T F_{0j}`, and
the differential identity at `(0,i,j)` gives `T F_{ij}`. Skew symmetry gives the other rows. The
resulting linear maps `C^i` and the bilinear map are defined on all arrays, without a slab.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (D Mat Setting comm matrix sign)
open DivCurl (arrayNorm)

/-! ### The constant maps on matrices -/

section Maps

/-- The terms without derivatives in the component `(μ,ν,κ)` of the covariant derivative,
`[A_μ,F_νκ] - ∑ (A_μ)^l_ν F_lκ - ∑ (A_μ)^l_κ F_νl`. -/
def slotTerms (A : Fin 4 → Mat) (F : Fin 4 → Fin 4 → Mat) (μ ν κ : Fin 4) : Mat :=
  comm (A μ) (F ν κ) - ∑ l, A μ l ν • F l κ - ∑ l, A μ l κ • F ν l

theorem slotTerms_add_left (A A' : Fin 4 → Mat) (F : Fin 4 → Fin 4 → Mat) (μ ν κ : Fin 4) :
    slotTerms (A + A') F μ ν κ = slotTerms A F μ ν κ + slotTerms A' F μ ν κ := by
  simp only [slotTerms,Connection.comm,Pi.add_apply,Matrix.add_apply,add_mul,mul_add,add_smul,
    Finset.sum_add_distrib]
  abel

theorem slotTerms_smul_left (c : ℝ) (A : Fin 4 → Mat) (F : Fin 4 → Fin 4 → Mat)
    (μ ν κ : Fin 4) : slotTerms (c • A) F μ ν κ = c • slotTerms A F μ ν κ := by
  simp only [slotTerms,Connection.comm,Pi.smul_apply,Matrix.smul_apply,smul_mul_assoc,mul_smul_comm,
    smul_assoc,← Finset.smul_sum,← smul_sub]

theorem slotTerms_add_right (A : Fin 4 → Mat) (F F' : Fin 4 → Fin 4 → Mat) (μ ν κ : Fin 4) :
    slotTerms A (F + F') μ ν κ = slotTerms A F μ ν κ + slotTerms A F' μ ν κ := by
  simp only [slotTerms,Connection.comm,Pi.add_apply,add_mul,mul_add,smul_add,Finset.sum_add_distrib]
  abel

theorem slotTerms_smul_right (c : ℝ) (A : Fin 4 → Mat) (F : Fin 4 → Fin 4 → Mat)
    (μ ν κ : Fin 4) : slotTerms A (c • F) μ ν κ = c • slotTerms A F μ ν κ := by
  simp only [slotTerms,Connection.comm,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,smul_comm _ c,
    ← Finset.smul_sum,← smul_sub]

/-- The rows of a skew family with the given rows `(0,j)` and `(i,j)`. -/
def assemble {N : Type*} [AddCommGroup N] (u : Fin 3 → N) (w : Fin 3 → Fin 3 → N)
    (μ ν : Fin 4) : N :=
  Fin.cases (motive := fun _ => N) (Fin.cases (motive := fun _ => N) 0 u ν)
    (fun i => Fin.cases (motive := fun _ => N) (-u i) (w i) ν) μ

theorem assemble_add {N : Type*} [AddCommGroup N] (u u' : Fin 3 → N) (w w' : Fin 3 → Fin 3 → N) :
    assemble (u + u') (w + w') = assemble u w + assemble u' w' := by
  funext μ ν
  cases μ using Fin.cases <;> cases ν using Fin.cases
  · exact (add_zero 0).symm
  · rfl
  · exact neg_add _ _
  · rfl

theorem assemble_smul {N : Type*} [AddCommGroup N] [Module ℝ N] (c : ℝ) (u : Fin 3 → N)
    (w : Fin 3 → Fin 3 → N) : assemble (c • u) (c • w) = c • assemble u w := by
  funext μ ν
  cases μ using Fin.cases <;> cases ν using Fin.cases
  · exact (smul_zero c).symm
  · rfl
  · exact (smul_neg c _).symm
  · rfl

/-- The map `C^k` on matrices. The row `(0,j)` is `F_kj`, and the row `(i,j)` is `-F_j0` for
`k = i` plus `-F_0i` for `k = j`. -/
def principalMap (k : Fin 3) : (Fin 4 → Fin 4 → Mat) →ₗ[ℝ] Fin 4 → Fin 4 → Mat where
  toFun X := assemble (fun j => X k.succ j.succ) fun i j =>
    (if k = i then -X j.succ 0 else 0) + if k = j then -X 0 i.succ else 0
  map_add' X X' := by
    rw [← assemble_add]
    refine congrArg (assemble _) (funext fun i => funext fun j => ?_)
    simp only [Pi.add_apply]
    split_ifs <;> abel
  map_smul' c X := by
    rw [RingHom.id_apply,← assemble_smul]
    refine congrArg (assemble _) (funext fun i => funext fun j => ?_)
    simp only [Pi.smul_apply,smul_add,smul_ite,smul_neg,smul_zero]

/-- The bilinear map on matrices. -/
def quadraticMap : (Fin 4 → Mat) →ₗ[ℝ] (Fin 4 → Fin 4 → Mat) →ₗ[ℝ] Fin 4 → Fin 4 → Mat :=
  LinearMap.mk₂ ℝ (fun A F => assemble
      (fun j => ∑ i : Fin 3, slotTerms A F i.succ i.succ j.succ - slotTerms A F 0 0 j.succ)
      fun i j => -slotTerms A F i.succ j.succ 0 - slotTerms A F j.succ 0 i.succ -
        slotTerms A F 0 i.succ j.succ)
    (fun A A' F => by
      rw [← assemble_add]
      refine congrArg₂ assemble (funext fun j => ?_) (funext fun i => funext fun j => ?_)
      · simp only [slotTerms_add_left,Finset.sum_add_distrib,Pi.add_apply]
        abel
      · simp only [slotTerms_add_left,Pi.add_apply]
        abel)
    (fun c A F => by
      rw [← assemble_smul]
      refine congrArg₂ assemble (funext fun j => ?_) (funext fun i => funext fun j => ?_)
      · simp only [slotTerms_smul_left,← Finset.smul_sum,← smul_sub,Pi.smul_apply]
      · simp only [slotTerms_smul_left,← smul_neg,← smul_sub,Pi.smul_apply])
    (fun A F F' => by
      rw [← assemble_add]
      refine congrArg₂ assemble (funext fun j => ?_) (funext fun i => funext fun j => ?_)
      · simp only [slotTerms_add_right,Finset.sum_add_distrib,Pi.add_apply]
        abel
      · simp only [slotTerms_add_right,Pi.add_apply]
        abel)
    fun c A F => by
      rw [← assemble_smul]
      refine congrArg₂ assemble (funext fun j => ?_) (funext fun i => funext fun j => ?_)
      · simp only [slotTerms_smul_right,← Finset.smul_sum,← smul_sub,Pi.smul_apply]
      · simp only [slotTerms_smul_right,← smul_neg,← smul_sub,Pi.smul_apply]

end Maps

/-! ### The Bianchi identities in the frame -/

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The components `(D_μ F)_{νκ}` of the covariant derivative of the curvature. -/
def curvatureD (p : M) (μ ν κ : Fin 4) : Mat :=
  matrix (D I (C.e μ)) (C.F ν κ) p + slotTerms (fun μ => C.A μ p) (fun μ ν => C.F μ ν p) μ ν κ

theorem curvatureD_eq (p : M) (μ ν κ : Fin 4) : curvatureD C p μ ν κ =
    C.covTwo C.Fform (C.e μ) (C.e ν) (C.e κ) p +
      comm (C.Aform p (C.e μ p)) (C.Fform p (C.e ν p) (C.e κ p)) := by
  have hd (ν : Fin 4) : C.metric.vectorDerivative (C.e ν) p (C.e μ p) =
      ∑ l, C.A μ p l ν • C.e l p := ((C.frame p).sum_repr _).symm
  rw [curvatureD,slotTerms,Setting.covTwo,hd,hd]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  change _ + (comm (C.A μ p) (C.F ν κ p) - ∑ l, C.A μ p l ν • C.F l κ p -
    ∑ l, C.A μ p l κ • C.F ν l p) = matrix (D I (C.e μ)) (C.F ν κ) p -
      ∑ l, C.A μ p l ν • C.F l κ p - ∑ l, C.A μ p l κ • C.F ν l p + comm (C.A μ p) (C.F ν κ p)
  abel

theorem curvatureD_entry (p : M) (μ ν κ α β : Fin 4) : curvatureD C p μ ν κ α β =
    (C.frame p).repr (C.metric.mixedDerivative p (C.e μ p) (C.e ν p) (C.e κ p) (C.e β p)) α := by
  rw [curvatureD_eq]
  exact (C.curvature_component (X := C.e μ) (C.smooth ν) (C.smooth κ) p α β).symm

/-- The differential Bianchi identity in the frame. -/
theorem curvatureD_cyclic (p : M) (μ ν κ : Fin 4) :
    curvatureD C p μ ν κ + curvatureD C p ν κ μ + curvatureD C p κ μ ν = 0 := by
  ext α β
  have h := congrArg (fun L => (C.frame p).repr (L (C.e β p)) α)
    (C.metric.second_bianchi_endomorphism (C.e μ p) (C.e ν p) (C.e κ p))
  simp only [LinearMap.add_apply,map_add,Finsupp.add_apply,LinearMap.zero_apply,map_zero,
    Finsupp.zero_apply] at h
  rw [Matrix.add_apply,Matrix.add_apply,curvatureD_entry,curvatureD_entry,curvatureD_entry]
  exact h

/-- The contracted Bianchi identity of a Ricci flat metric in the frame. -/
theorem curvatureD_trace (hv : C.metric.Vacuum) (p : M) (ν : Fin 4) :
    curvatureD C p 0 0 ν = ∑ i : Fin 3, curvatureD C p i.succ i.succ ν := by
  have h : ∑ μ, sign μ • curvatureD C p μ μ ν = 0 := by
    ext α β
    rw [Matrix.sum_apply]
    refine (Finset.sum_congr rfl fun μ _ => ?_).trans (C.vacuum_trace hv ν α β p)
    exact congrArg (sign μ * ·) (curvatureD_entry C p μ μ ν α β)
  simp only [Fin.sum_univ_succ (n := 3),Connection.sign_zero,Connection.sign_succ,neg_one_smul,
    one_smul] at h
  exact neg_add_eq_zero.mp h

theorem matrix_F_swap (X : ∀ p : M, TangentSpace I p) (p : M) (μ ν : Fin 4) :
    matrix (D I X) (C.F μ ν) p = -matrix (D I X) (C.F ν μ) p := by
  have h : C.F μ ν = fun q => -C.F ν μ q := funext fun q => C.Fform_alt q _ _
  rw [h]
  ext α β
  change mvfderiv I (fun q => -C.F ν μ q α β) p (X p) = _
  rw [mvfderiv_fun_neg]
  rfl

/-- The normal derivative of all curvature matrices. -/
theorem matrix_evolution (hv : C.metric.Vacuum) (p : M) :
    (fun μ ν => matrix C.T (C.F μ ν) p) =
      ∑ k : Fin 3, principalMap k (fun μ ν => matrix (D I (C.e k.succ)) (C.F μ ν) p) +
        quadraticMap (fun μ => C.A μ p) fun μ ν => C.F μ ν p := by
  have hr (j : Fin 3) : matrix C.T (C.F 0 j.succ) p =
      ∑ k : Fin 3, matrix (D I (C.e k.succ)) (C.F k.succ j.succ) p +
        (∑ k : Fin 3, slotTerms (fun μ => C.A μ p) (fun μ ν => C.F μ ν p) k.succ k.succ j.succ -
          slotTerms (fun μ => C.A μ p) (fun μ ν => C.F μ ν p) 0 0 j.succ) := by
    have h := curvatureD_trace C hv p j.succ
    simp only [curvatureD,Finset.sum_add_distrib] at h
    rw [← add_sub_assoc,← h,add_sub_cancel_right]
    rfl
  funext μ ν
  rw [Pi.add_apply,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  cases μ using Fin.cases with
  | zero =>
    cases ν using Fin.cases with
    | zero =>
      have h := matrix_F_swap C (C.e 0) p 0 0
      have h₀ : matrix C.T (C.F 0 0) p = 0 :=
        Matrix.ext fun α β => self_eq_neg.mp (congrFun (congrFun h α) β)
      refine h₀.trans ?_
      change (0 : Mat) = ∑ k : Fin 3, 0 + 0
      rw [Finset.sum_const_zero,add_zero]
    | succ j => exact hr j
  | succ i =>
    cases ν using Fin.cases with
    | zero =>
      refine (matrix_F_swap C (C.e 0) p i.succ 0).trans ((congrArg Neg.neg (hr i)).trans ?_)
      rw [neg_add,← Finset.sum_neg_distrib]
      rfl
    | succ j =>
      have h := curvatureD_cyclic C p 0 i.succ j.succ
      change matrix (D I (C.e 0)) (C.F i.succ j.succ) p =
        ∑ k : Fin 3, ((if k = i then -matrix (D I (C.e k.succ)) (C.F j.succ 0) p else 0) +
          if k = j then -matrix (D I (C.e k.succ)) (C.F 0 i.succ) p else 0) +
        (-slotTerms (fun μ => C.A μ p) (fun μ ν => C.F μ ν p) i.succ j.succ 0 -
          slotTerms (fun μ => C.A μ p) (fun μ ν => C.F μ ν p) j.succ 0 i.succ -
          slotTerms (fun μ => C.A μ p) (fun μ ν => C.F μ ν p) 0 i.succ j.succ)
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',if_pos (Finset.mem_univ i),
        if_pos (Finset.mem_univ j)]
      refine sub_eq_zero.mp (Eq.trans ?_ h)
      simp only [curvatureD]
      abel

end Setting

/-! ### The maps on arrays -/

section Arrays

/-- Arrays with the entries `(F_{μν})^α_β` as families of matrices. -/
def curvatureArrays : ((Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → Fin 4 → Mat) where
  toFun X μ ν := Matrix.of fun α β => X ((μ,ν),α,β)
  invFun Y a := Y a.1.1 a.1.2 a.2.1 a.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Arrays with the entries `(A_μ)^α_β` as families of matrices. -/
def connectionArrays : (Fin 4 × Fin 4 × Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → Mat) where
  toFun X μ := Matrix.of fun α β => X (μ,α,β)
  invFun Y a := Y a.1 a.2.1 a.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The constant linear map `C^k` on curvature arrays. -/
def principal (k : Fin 3) : ((Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ]
    (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ :=
  curvatureArrays.symm.toLinearMap ∘ₗ principalMap k ∘ₗ curvatureArrays.toLinearMap

/-- The constant bilinear map on a connection array and a curvature array. -/
def quadratic : (Fin 4 × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] ((Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ]
    (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ :=
  (quadraticMap.compl₁₂ connectionArrays.toLinearMap curvatureArrays.toLinearMap).compr₂
    curvatureArrays.symm.toLinearMap

/-- A linear map of finite arrays is bounded in the Euclidean lengths. -/
theorem linear_length {κ κ' : Type*} [Fintype κ] [Fintype κ'] (L : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ X, arrayNorm (L X) ≤ K * arrayNorm X := by
  let L' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ' := LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (κ' → ℝ)).symm.toLinearMap ∘ₗ L ∘ₗ
      (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap)
  refine ⟨‖L'‖,norm_nonneg _,fun X => ?_⟩
  rw [DivCurl.arrayNorm_eq,DivCurl.arrayNorm_eq]
  exact L'.le_opNorm (WithLp.toLp 2 X)

/-- A bilinear map of finite arrays is bounded in the Euclidean lengths. -/
theorem bilinear_length {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ'']
    (L : (κ → ℝ) →ₗ[ℝ] (κ' → ℝ) →ₗ[ℝ] κ'' → ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ X Y, arrayNorm (L X Y) ≤ K * (arrayNorm X * arrayNorm Y) := by
  classical
  let L' : (κ × κ' → ℝ) →ₗ[ℝ] κ'' → ℝ := ∑ a : κ, ∑ b : κ',
    (LinearMap.proj (R := ℝ) (φ := fun _ : κ × κ' => ℝ) (a,b)).smulRight
      (L (Pi.single a 1) (Pi.single b 1))
  obtain ⟨K,hK,h⟩ := linear_length L'
  refine ⟨K,hK,fun X Y => ?_⟩
  have he : L X Y = L' fun c => X c.1 * Y c.2 := by
    have hX : X = ∑ a, X a • Pi.single a (1:ℝ) := pi_eq_sum_univ' X
    have hY : Y = ∑ b, Y b • Pi.single b (1:ℝ) := pi_eq_sum_univ' Y
    have h₁ : L X = ∑ a, X a • L (Pi.single a 1) := by
      conv_lhs => rw [hX]
      simp only [map_sum,map_smul]
    have h₂ (a : κ) : L (Pi.single a 1) Y = ∑ b, Y b • L (Pi.single a 1) (Pi.single b 1) := by
      conv_lhs => rw [hY]
      simp only [map_sum,map_smul]
    simp only [h₁,LinearMap.sum_apply,LinearMap.smul_apply,h₂,Finset.smul_sum,smul_smul,L',
      LinearMap.smulRight_apply,LinearMap.proj_apply]
  rw [he,← DivCurl.arrayNorm_product]
  exact h _

end Arrays

/-- **Lemma** `st:remainder-flux:Bianchi-T`. The maps `principal` and `quadratic` are defined
before the slab. They are bounded in the Euclidean lengths of the arrays. -/
theorem curvature_evolution {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Setting I g t) (hv : C.metric.Vacuum) (p : M) : time C (curvatureField C) p =
      ∑ k, principal k (fun b => grad C (curvatureField C) p (k,b)) +
        quadratic (connectionField C p) (curvatureField C p) := by
  have h := congrArg curvatureArrays.symm (matrix_evolution C hv p)
  rw [map_add,map_sum] at h
  exact h

end Curvature.Recovery
