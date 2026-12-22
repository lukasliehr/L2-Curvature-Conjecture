import Curvature.Connection.Equations.Potential

/-!
# The potential equation for the connection matrices

Lemma `st:connection:potential`, parts (b), (c) and (d), and the matrix case
of part (a). Testing part (a) with the coframe identifies the traced second
derivative of a frame field. In vacuum the divergence of the antisymmetrized
derivative of a one-form is the difference of its wave operator and the
derivative of its divergence. The connection and an exact differential are
the two cases used later.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

open Tensor

theorem insertion_add {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {s : ℕ}
    (x y : V) (F : Tensor V 0 (s + 1)) :
    Tensor.insert 0 (x + y) F = Tensor.insert 0 x F + Tensor.insert 0 y F := by
  apply (components (finBasis ℝ V) 0 s).injective
  funext ⟨I, J⟩
  simp only [map_add, Pi.add_apply, insert_first, add_mul, Finset.sum_add_distrib]

theorem insertion_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {s : ℕ}
    (c : ℝ) (x : V) (F : Tensor V 0 (s + 1)) :
    Tensor.insert 0 (c • x) F = c • Tensor.insert 0 x F := by
  apply (components (finBasis ℝ V) 0 s).injective
  funext ⟨I, J⟩
  simp only [map_smul, Pi.smul_apply, insert_first, smul_eq_mul, Finset.mul_sum, mul_assoc]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {X Y : ∀ p : M, TangentSpace I p}
    {η : ∀ p : M, Dual ℝ (TangentSpace I p)}

local notation "B" => finBasis ℝ E

/-- The wave operator on a matrix-valued one-form, entry by entry. -/
def boxOneMatrix (W : ∀ p : M, TangentSpace I p →ₗ[ℝ] Mat) (p : M) (x : TangentSpace I p) : Mat :=
  Matrix.of fun u v => C.boxOne (slot W u v) p x

/-- The antisymmetrized external derivative of a real one-form. -/
def curlOne (η : ∀ p : M, Dual ℝ (TangentSpace I p)) (p : M) :
    LinearMap.BilinForm ℝ (TangentSpace I p) :=
  letI := tangent_finite I p
  let T := Cap.localDerivative C.atlas g B (External.one I η) p
  LinearMap.mk₂ ℝ (fun x y => oneFormEquiv _ (Tensor.insert 0 x T) y -
      oneFormEquiv _ (Tensor.insert 0 y T) x)
    (fun x x' y => by simp only [insertion_add, map_add, LinearMap.add_apply]; ring)
    (fun c x y => by
      simp only [insertion_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sub])
    (fun x y y' => by simp only [insertion_add, map_add, LinearMap.add_apply]; ring)
    (fun c x y => by
      simp only [insertion_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sub])

theorem curlOne_apply (hη : ∀ i, SmoothScalar I fun q => η q (C.e i q)) (hX : SmoothField I X)
    (hY : SmoothField I Y) (p : M) :
    C.curlOne η p (X p) (Y p) = C.covReal η X Y p - C.covReal η Y X p := by
  rw [← C.alongOne_apply hη X hY, ← C.alongOne_apply hη Y hX]
  rfl

/-- The antisymmetrized external derivative of a matrix-valued one-form. -/
def curlMatrix (W : ∀ p : M, TangentSpace I p →ₗ[ℝ] Mat) (p : M) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] Mat :=
  LinearMap.mk₂ ℝ (fun x y => Matrix.of fun u v => C.curlOne (slot W u v) p x y)
    (fun x x' y => by ext u v; simp) (fun c x y => by ext u v; simp)
    (fun x y y' => by ext u v; simp) (fun c x y => by ext u v; simp)

theorem curlMatrix_apply {W : ∀ p : M, TangentSpace I p →ₗ[ℝ] Mat}
    (hW : ∀ i u v, SmoothScalar I fun q => W q (C.e i q) u v) (hX : SmoothField I X)
    (hY : SmoothField I Y) (p : M) :
    C.curlMatrix W p (X p) (Y p) = C.covOne W X Y p - C.covOne W Y X p := by
  ext u v
  exact C.curlOne_apply (η := slot W u v) (fun i => hW i u v) hX hY p

section Values
variable {w : Fin 4 → smoothAlgebra I M} (hw : ∀ i q, η q (C.e i q) = (w i).1 q)
include hw

theorem frame_smooth (i : Fin 4) : SmoothScalar I fun q => η q (C.e i q) := by
  simp only [hw]
  exact (w i).2

theorem ev_dOne (μ ν : Fin 4) (p : M) :
    C.covReal η (C.e μ) (C.e ν) p = ev I p (C.algebra.dOne w μ ν) := by
  rw [covReal, C.derivative_frame]
  simp only [map_sum, map_smul, smul_eq_mul, hw, FrameAlgebra.dOne, map_sub, map_mul]
  rfl

theorem alongOne_frame (μ ν : Fin 4) (p : M) :
    C.alongOne η (C.e μ) p (C.e ν p) = ev I p (C.algebra.dOne w μ ν) := by
  rw [C.alongOne_apply (C.frame_smooth hw) (C.e μ) (Y := C.e ν) (C.smooth ν), C.ev_dOne hw]

/-- The traced second derivative of a one-form in the frame algebra. -/
theorem ev_boxOne (ν : Fin 4) (p : M) :
    C.boxOne η p (C.e ν p) = ev I p (C.algebra.dtwo (C.algebra.dOne w) ν) := by
  have hη := C.frame_smooth hw
  have hd (Z : ∀ q : M, TangentSpace I q) (c : Fin 4 → ℝ) (hZ : Z p = ∑ l, c l • C.e l p) :
      C.covReal η Z (C.e ν) p = ∑ l, c l * ev I p (C.algebra.dOne w l ν) := by
    simp only [← C.ev_dOne hw, covReal, D, hZ, map_sum, map_smul, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
  rw [C.boxOne_apply hη (X := C.e ν) (C.smooth ν), FrameAlgebra.dtwo, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul, hd _ _ (C.derivative_frame p (C.e μ p) μ), covReal,
    C.derivative_frame]
  simp only [map_sub, map_sum, map_mul, map_smul, smul_eq_mul, C.alongOne_frame hw]
  exact congrArg (sign μ * ·) (sub_right_comm _ _ _)

/-- The second derivative of a frame field, tested against a one-form. -/
theorem pairing_boxField (ν : Fin 4) (p : M) : η p (C.boxField (C.e ν) p) =
    ∑ l, (C.Q p + C.squareA p) l ν * η p (C.e l p) := by
  have h := C.box_pairing (C.frame_smooth hw) (X := C.e ν) (C.smooth ν) p
  have h' := congrArg (ev I p) (C.algebra.box_component' w ν)
  have hf : (fun q => η q (C.e ν q)) = (w ν).1 := funext (hw ν)
  have hc (μ : Fin 4) : C.covReal η (C.e μ)
      (fun q => C.metric.vectorDerivative (C.e ν) q (C.e μ q)) p =
        ∑ l, C.A μ p l ν * ev I p (C.algebra.dOne w μ l) := by
    have hD : SmoothField I fun q => C.metric.vectorDerivative (C.e ν) q (C.e μ q) :=
      C.metric.smooth_vectorDerivative C.atlas (Z := C.e μ) (X := C.e ν) (C.smooth μ) (C.smooth ν)
    refine (C.alongOne_apply (C.frame_smooth hw) (C.e μ) hD p).symm.trans ?_
    rw [C.derivative_frame]
    simp only [map_sum, map_smul, smul_eq_mul, C.alongOne_frame hw]
    rfl
  rw [C.ev_box, ← hf, h, map_add, map_add, C.ev_boxOne hw, add_assoc, add_assoc] at h'
  have hm : ev I p (2 * ∑ μ, sign μ • ∑ l, C.algebra.A μ l ν * C.algebra.dOne w μ l) =
      2 * ∑ μ, sign μ * ∑ l, C.A μ p l ν * ev I p (C.algebra.dOne w μ l) := by
    simp only [map_mul, map_sum, map_smul, smul_eq_mul, map_ofNat]
    rfl
  simp only [hc, hm] at h'
  have hs (l : Fin 4) : ev I p (C.algebra.Q l ν + C.algebra.square l ν) =
      (C.Q p + C.squareA p) l ν := by
    rw [← C.evm_Q, ← C.evm_square]
    rfl
  rw [add_left_cancel (add_left_cancel h'), map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hs, hw]; rfl

/-- The divergence of the antisymmetrized derivative of a real one-form. -/
theorem curlOne_divergence (hv : C.metric.Vacuum) (ν : Fin 4) (p : M) :
    C.divTwo (C.curlOne η) ν p =
      C.boxOne η p (C.e ν p) - D I (C.e ν) (C.divOne η) p := by
  have hη := C.frame_smooth hw
  have hd : C.divOne η = (C.algebra.ddiv w).1 := funext fun q => C.ev_ddiv hw q
  rw [C.ev_dtwo (w := fun μ κ => C.algebra.dOne w μ κ - C.algebra.dOne w κ μ)
    (fun i j q => by
      rw [C.curlOne_apply hη (X := C.e i) (Y := C.e j) (C.smooth i) (C.smooth j),
        C.ev_dOne hw, C.ev_dOne hw]
      rfl), C.algebra.curl_divergence (C.algebra_vacuum hv).ricci, map_sub, C.ev_boxOne hw, hd]
  rfl

end Values

/-- The traced second derivative of a frame field. -/
theorem boxField_frame (ν : Fin 4) (p : M) :
    C.boxField (C.e ν) p = ∑ l, (C.Q p + C.squareA p) l ν • C.e l p := by
  refine (C.frame p).ext_elem fun κ => ?_
  have h := C.pairing_boxField (η := fun q => (C.frame q).coord κ)
    (w := fun l => algebraMap ℝ _ (if l = κ then 1 else 0)) (fun l q => by
      change (C.frame q).repr (C.frame q l) κ = if l = κ then 1 else 0
      rw [Basis.repr_self, Finsupp.single_apply]) ν p
  refine h.trans ?_
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; rfl

/-- The wave operator on the pairing of a matrix-valued one-form with a field. -/
theorem box_pairing_matrix {W : ∀ p : M, TangentSpace I p →ₗ[ℝ] Mat}
    (hW : ∀ i u v, SmoothScalar I fun q => W q (C.e i q) u v) (hX : SmoothField I X) (p : M) :
    matrix C.box (fun q => W q (X q)) p = C.boxOneMatrix W p (X p) +
      (2 : ℝ) • ∑ μ : Fin 4, sign μ •
        C.covOne W (C.e μ) (fun q => C.metric.vectorDerivative X q (C.e μ q)) p +
      W p (C.boxField X p) := by
  ext u v
  have h := C.box_pairing (η := slot W u v) (fun i => hW i u v) hX p
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact h

/-- In vacuum the antisymmetrized derivative of a matrix-valued one-form has the
expected divergence. -/
theorem curlMatrix_divergence (hv : C.metric.Vacuum) {W : ∀ p : M, TangentSpace I p →ₗ[ℝ] Mat}
    (hW : ∀ i u v, SmoothScalar I fun q => W q (C.e i q) u v) (ν : Fin 4) (p : M) :
    C.divTwoMatrix (C.curlMatrix W) ν p =
      C.boxOneMatrix W p (C.e ν p) - matrix (D I (C.e ν)) (C.divMatrix W) p := by
  ext u v
  exact C.curlOne_divergence (η := slot W u v)
    (w := fun i => ⟨fun q => W q (C.e i q) u v, hW i u v⟩) (fun _ _ => rfl) hv ν p

/-- The wave operator on the connection one-form. -/
theorem boxOne_connection (hv : C.metric.Vacuum) (ν : Fin 4) (p : M) :
    C.boxOneMatrix C.Aform p (C.e ν p) - matrix (D I (C.e ν)) C.Q p = C.Jform p (C.e ν p) := by
  have hA (i u v : Fin 4) : SmoothScalar I fun q => C.Aform q (C.e i q) u v :=
    C.smooth_Aform (C.smooth i) u v
  have h := C.curlMatrix_divergence hv hA ν p
  have hc : C.divTwoMatrix (C.curlMatrix C.Aform) ν p = C.divTwoMatrix C.Hform ν p := by
    have hs (i j : Fin 4) (q : M) :
        C.curlMatrix C.Aform q (C.e i q) (C.e j q) = C.Hform q (C.e i q) (C.e j q) := by
      rw [C.curlMatrix_apply hA (X := C.e i) (Y := C.e j) (C.smooth i) (C.smooth j),
        C.Hform_eq (X := C.e i) (Y := C.e j) (C.smooth i) (C.smooth j)]
    rw [C.evm_dtwo (w := C.algebra.H) fun i j q => (hs i j q).trans (C.evm_H i j q).symm,
      C.evm_dtwo (w := C.algebra.H) fun i j q => (C.evm_H i j q).symm]
  rw [← C.divergence_H hv, ← hc, h]
  rfl

/-- In vacuum the wave operator commutes with the exterior derivative of functions. -/
theorem boxOne_differential (hv : C.metric.Vacuum) {f : M → ℝ} (hf : SmoothScalar I f) (p : M)
    (x : TangentSpace I p) :
    C.boxOne (fun q => (mvfderiv I f q).toLinearMap) p x = mvfderiv I (C.box f) p x := by
  let u : smoothAlgebra I M := ⟨f, hf⟩
  have hν (ν : Fin 4) : C.boxOne (fun q => (mvfderiv I f q).toLinearMap) p (C.e ν p) =
      mvfderiv I (C.box f) p (C.e ν p) := by
    have hs : C.algebra.dOne (fun l => C.algebra.D l u) =
        fun μ κ => C.algebra.dOne (fun l => C.algebra.D l u) κ μ :=
      funext fun μ => funext fun κ => C.algebra.dOne_symm u μ κ
    have hb : C.box f = (C.algebra.box u).1 := funext fun q => (C.ev_box q u).symm
    rw [C.ev_boxOne (w := fun l => C.algebra.D l u) (fun _ _ => rfl), hs,
      C.algebra.dtwo_flip (C.algebra_vacuum hv).ricci, hb]
    rfl
  rw [C.decompose p x, map_sum]
  simp only [map_smul, smul_eq_mul, ← hν, boxOne, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The potential equation for the connection matrices in vacuum. -/
theorem potential_equation (hv : C.metric.Vacuum) (ν : Fin 4) (p : M) :
    matrix C.box (C.A ν) p = matrix (D I (C.e ν)) C.Q p + C.Jform p (C.e ν p) +
      (2 : ℝ) • ∑ μ, ∑ l, C.raisedA μ p l ν • matrix (D I (C.e μ)) (C.A l) p +
      ∑ l, C.Q p l ν • C.A l p - ∑ l, C.squareA p l ν • C.A l p := by
  ext u v
  have h := congrArg (ev I p) ((C.algebra_vacuum hv).box_A ν u v)
  have hQ : (C.algebra.Q u v).1 = fun q => C.Q q u v :=
    funext fun q => congrArg (fun U : Mat => U u v) (C.evm_Q (p := q))
  have hQ' (l : Fin 4) : ev I p (C.algebra.Q l ν) = C.Q p l ν :=
    congrArg (fun U : Mat => U l ν) (C.evm_Q (p := p))
  have hs (l : Fin 4) : ev I p (C.algebra.square l ν) = C.squareA p l ν :=
    congrArg (fun U : Mat => U l ν) (C.evm_square (p := p))
  have hJ : ev I p (C.algebra.J ν u v) = C.current ν p u v :=
    congrArg (fun U : Mat => U u v) (C.evm_J ν p)
  simp only [map_add, map_mul, map_sum, map_smul, map_sub, map_ofNat, C.ev_box, C.ev_D, hQ, hQ',
    hs, hJ] at h
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    C.Jform_frame, raisedA, mul_assoc, ← Finset.mul_sum]
  refine h.trans ?_
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact (add_sub_assoc _ _ _).symm

end Curvature.Connection.Setting
