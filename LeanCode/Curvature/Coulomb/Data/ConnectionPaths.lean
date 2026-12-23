import Curvature.Coulomb.Data.FermiFrame
import Curvature.Coulomb.Data.SlotArrays

/-!
# The connection of a path of metrics

For `st:fd042-1:connection-bounds`. The Christoffel symbols are the inverse metric matrix applied to
a linear function of the first derivatives of the matrix. The rotational one-form of a frame is
`Eᵀ G (∂_i E + L_i E)`, and the covariant derivative subtracts one contraction with the symbols
for each slot. In every product all factors but one are paths in `C_b^r`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Chart (christoffel)
open CoordinateDensity (matrix form metric_on)
open Sobolev (axis classicalGradient Gradient)
open Window (BoundedPath SobolevPath bilinear)

local notation "I" => 𝓘(ℝ, X)

section Pointwise

/-- The part of the Christoffel symbols which is linear in the derivatives of the matrix. -/
def koszulArray (i j : Fin 3) : Gradient 3 Mat₃ →ₗ[ℝ] X where
  toFun D := WithLp.toLp 2 fun l => (1/2:ℝ) * (D i j l + D j i l - D l i j)
  map_add' D D' := PiLp.ext fun l => by
    change (1/2:ℝ) * ((D i j l + D' i j l) + (D j i l + D' j i l) - (D l i j + D' l i j)) =
      (1/2:ℝ) * (D i j l + D j i l - D l i j) + (1/2:ℝ) * (D' i j l + D' j i l - D' l i j)
    ring
  map_smul' c D := PiLp.ext fun l => by
    change (1/2:ℝ) * (c * D i j l + c * D j i l - c * D l i j) =
      c * ((1/2:ℝ) * (D i j l + D j i l - D l i j))
    ring

variable {g : BilinearField I X} (hg : IsRiemannian I g) (x : X)
include hg

theorem matrix_smooth : ContDiff ℝ ∞ (matrix g) := by
  refine smooth_matrix.mpr fun i j => ?_
  exact contDiffOn_univ.mp (((metric_on hg).smooth.clm_apply
    (contDiffOn_const (c := axis i))).clm_apply (contDiffOn_const (c := axis j)))

/-- The entries of the gradient of the metric matrix. -/
theorem gradient_matrix (l i j : Fin 3) : (classicalGradient (matrix g) x) l i j =
    fderiv ℝ (form g) x (axis l) (axis i) (axis j) := by
  have hm : HasFDerivAt (matrix g) (fderiv ℝ (matrix g) x) x :=
    ((matrix_smooth hg).differentiable (by simp) x).hasFDerivAt
  have hf : HasFDerivAt (form g) (fderiv ℝ (form g) x) x :=
    ((contDiffOn_univ.mp (metric_on hg).smooth).differentiable (by simp) x).hasFDerivAt
  have h₁ := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp x hm
  have h₂ := (hf.clm_apply (hasFDerivAt_const (axis i : X) x)).clm_apply
    (hasFDerivAt_const (axis j : X) x)
  have h₃ := DFunLike.congr_fun (h₁.unique h₂) (axis l)
  refine h₃.trans ?_
  simp

omit hg in
/-- The metric on a vector given by its coordinates. -/
theorem form_left (v u : X) : form g x v u = ∑ k, v k * form g x (axis k) u := by
  refine (congrArg (fun w : X => form g x w u) (sum_axis v).symm).trans ?_
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul]

theorem christoffel_koszul (i j : Fin 3) : christoffel (form g) x (axis i) (axis j) =
    Matrix.toEuclideanLin (matrix g x)⁻¹ (koszulArray i j (classicalGradient (matrix g) x)) := by
  set z : X := christoffel (form g) x (axis i) (axis j) with hz
  have hd : IsUnit (matrix g x).det := by
    have h := density_positive hg x
    exact (Real.sqrt_pos.mp h).ne'.isUnit
  have hs (l : Fin 3) : (matrix g x).mulVec z l =
      koszulArray i j (classicalGradient (matrix g) x) l := by
    have h₁ : (matrix g x).mulVec z l = form g x z (axis l) := by
      rw [form_left]
      change ∑ k, matrix g x l k * z k = _
      exact Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans
        (congrArg (z k * ·) (hg.symm x (axis l) (axis k)))
    rw [h₁,hz,(metric_on hg).christoffel_lower (mem_univ x)]
    change _ = (1/2:ℝ) * ((classicalGradient (matrix g) x) i j l +
      (classicalGradient (matrix g) x) j i l - (classicalGradient (matrix g) x) l i j)
    rw [gradient_matrix hg,gradient_matrix hg,gradient_matrix hg]
  have he : (koszulArray i j (classicalGradient (matrix g) x)).ofLp = (matrix g x).mulVec z.ofLp :=
    funext fun l => (hs l).symm
  refine PiLp.ext fun p => ?_
  change z.ofLp p =
    ((matrix g x)⁻¹.mulVec (koszulArray i j (classicalGradient (matrix g) x)).ofLp) p
  rw [he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hd,Matrix.one_mulVec]

omit hg in
/-- The symbols in the second argument. -/
theorem christoffel_expand (u v : X) : christoffel (form g) x u v =
    ∑ q, v q • christoffel (form g) x u (axis q) := by
  conv_lhs => rw [← sum_axis v,map_sum]
  exact Finset.sum_congr rfl fun q _ => map_smul _ _ _

omit hg in
/-- The rotational one-form on an axis, as a product of matrices. -/
theorem form_frame (E : Fin 3 → X) (w : Fin 3 → X) (a b : Fin 3) :
    ((frameArray E).transpose * matrix g x * frameArray w) a b = form g x (E a) (w b) := by
  have h (u v : X) : form g x u v = ∑ p, ∑ l, u l * matrix g x l p * v p := by
    have hv : form g x u v = ∑ p, v p * form g x u (axis p) := by
      refine (congrArg (form g x u) (sum_axis v).symm).trans ?_
      simp only [map_sum,map_smul,smul_eq_mul]
    rw [hv]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [form_left,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = u l * form g x (axis l) (axis p) * v p
    ring
  rw [h,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  rfl

theorem rotational_axis {E : Fin 3 → X → X} (hE : ∀ j, ContDiff ℝ ∞ (E j)) (i : Fin 3) :
    rotational hg.toSmoothMetric E x (tupleAxis fun _ : Fin 1 => i) =
      (frameArray fun j => E j x).transpose * matrix g x *
        (fderiv ℝ (fun y => frameArray fun j => E j y) x (axis i) +
          (frameArray fun q => christoffel (form g) x (axis i) (axis q)) *
            frameArray fun j => E j x) := by
  have hm : fderiv ℝ (fun y => frameArray fun j => E j y) x (axis i) +
      (frameArray fun q => christoffel (form g) x (axis i) (axis q)) *
        (frameArray fun j => E j x) =
      frameArray fun b => fderiv ℝ (E b) x (axis i) + christoffel (form g) x (axis i) (E b x) := by
    ext p b
    have hF : HasFDerivAt (fun y => frameArray fun j => E j y)
        (fderiv ℝ (fun y => frameArray fun j => E j y) x) x := by
      refine ((smooth_matrix.mpr fun p b => ?_).differentiable (by simp) x).hasFDerivAt
      exact (EuclideanSpace.proj p : X →L[ℝ] ℝ).contDiff.comp (hE b)
    have h₁ := (LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℝ p b)).hasFDerivAt.comp x hF
    have h₂ := (EuclideanSpace.proj p : X →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hE b).differentiable (by simp) x).hasFDerivAt
    have h₃ := DFunLike.congr_fun (h₁.unique h₂) (axis i)
    have h₄ : (christoffel (form g) x (axis i) (E b x)) p =
        ((frameArray fun q => christoffel (form g) x (axis i) (axis q)) *
          (frameArray fun j => E j x)) p b := by
      refine (congrArg (EuclideanSpace.proj p : X →L[ℝ] ℝ)
        (christoffel_expand x (axis i) (E b x))).trans ?_
      rw [map_sum,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    exact congrArg₂ (· + ·) h₃ h₄.symm
  rw [hm]
  ext a b
  rw [form_frame]
  refine (rotational_apply _ _ _ _ _ _).trans ?_
  have hv := vectorDerivative_cartesian hg (hE b) x (axis i)
  exact (congrArg (fun v : X => form g x v (E a x)) hv).trans (hg.symm x _ _)

omit hg in
/-- A multilinear map with one general vector in slot j. -/
theorem update_axes {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    (U : MultilinearMap ℝ (fun _ : Fin i => X) V) (w : Fin i → X) (j : Fin i) (v : X) :
    U (update w j v) = ∑ p, v p • U (update w j (axis p)) := by
  conv_lhs => rw [← sum_axis v]
  rw [U.map_update_sum]
  exact Finset.sum_congr rfl fun p _ => U.map_update_smul _ _ _ _

end Pointwise

section Paths

variable {a b : ℝ} {k : ℕ∞} {g : ℝ → BilinearField I X}
    (hg : ∀ t ∈ Icc a b, IsRiemannian I (g t))
    (hD : ∀ r, SobolevPath a b k r fun t => classicalGradient (matrix (g t)))
    (hi : ∀ r, BoundedPath a b k r fun t x => (matrix (g t) x)⁻¹)
include hg hD hi

/-- The Christoffel symbols on two axes are paths in every `Hʳ`. -/
theorem symbols_path (r : ℕ) (i j : Fin 3) :
    SobolevPath a b k r fun t x => christoffel (form (g t)) x (axis i) (axis j) := by
  have h₁ := (hD r).linear (LinearMap.toContinuousLinearMap (koszulArray i j))
  have h₂ := SobolevPath.apply₂ (bilinear
    ((Matrix.toEuclideanLin : Mat₃ ≃ₗ[ℝ] X →ₗ[ℝ] X).toLinearMap)) (hi r) h₁
  exact h₂.congr fun t ht => funext fun x => christoffel_koszul (hg t ht) x i j

/-- The Christoffel symbols on two axes are paths in every `C_b^r`. -/
theorem symbols_bounded (r : ℕ) (i j : Fin 3) :
    BoundedPath a b k r fun t x => christoffel (form (g t)) x (axis i) (axis j) := by
  refine (symbols_path hg hD hi (r+2) i j).bounded fun t ht => ?_
  have hs := contDiffOn_univ.mp (metric_on (hg t ht)).smooth_christoffel
  exact ((hs.clm_apply contDiff_const).clm_apply contDiff_const).continuous

/-- The covariant derivative of a path of smooth fields is a path of the same kind. -/
theorem cov_path {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {i : ℕ} {G : ℝ → Field X V i} (hs : ∀ t ∈ Icc a b, Smooth (G t))
    (hG : ∀ r, SobolevPath a b k r fun t => slotArray (G t)) {C : ℝ → Field X V (i+1)}
    (hC : ∀ t (ht : t ∈ Icc a b), C t = cov (hg t ht).toSmoothMetric (G t)) (r : ℕ) :
    SobolevPath a b k r fun t => slotArray (C t) := by
  refine SobolevPath.pi (f := fun t x K => C t x (tupleAxis K)) fun K => ?_
  let K' : Fin i → Fin 3 := Fin.tail K
  have h₁ : SobolevPath a b k r fun t x =>
      fderiv ℝ (fun y => G t y (tupleAxis K')) x (axis (K 0)) :=
    ((hG (r+1)).entry K').partial (fun t ht => (hs t ht).entry (tupleAxis K')) (K 0)
  have h₂ (j : Fin i) (p : Fin 3) : SobolevPath a b k r fun t x =>
      (christoffel (form (g t)) x (axis (K 0)) (axis (K' j))) p •
        G t x (tupleAxis (update K' j p)) :=
    SobolevPath.apply₂ (ContinuousLinearMap.lsmul ℝ ℝ)
      ((symbols_bounded hg hD hi r (K 0) (K' j)).linear (EuclideanSpace.proj p : X →L[ℝ] ℝ))
        ((hG r).entry (update K' j p))
  have h₃ := h₁.add ((SobolevPath.sum Finset.univ fun j _ => SobolevPath.sum Finset.univ
    fun p _ => h₂ j p).linear (-ContinuousLinearMap.id ℝ V))
  refine h₃.congr fun t ht => funext fun x => ?_
  have hK : (tupleAxis K : Fin (i+1) → X) = Fin.cons (axis (K 0)) (tupleAxis K') := by
    refine funext fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  rw [hC t ht,hK]
  refine (cov_cartesian (hg t ht) (hs t ht) x (axis (K 0)) (tupleAxis K')).trans ?_
  rw [sub_eq_add_neg]
  refine congrArg (fun z => _ + -z) (Finset.sum_congr rfl fun j _ => ?_)
  refine (update_axes (G t x) (tupleAxis K') j _).trans (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg (fun w => _ • G t x w) (funext fun l => ?_)
  rcases eq_or_ne l j with rfl | hl
  · simp [tupleAxis]
  · simp [tupleAxis,hl]

/-- The rotational one-form of a path of frames. -/
theorem rotational_path (hG : ∀ r, BoundedPath a b k r fun t => matrix (g t))
    {E : ℝ → Fin 3 → X → X} (hE : ∀ t ∈ Icc a b, ∀ j, ContDiff ℝ ∞ (E t j))
    (hb : ∀ r, BoundedPath a b k r fun t x => frameArray fun j => E t j x)
    (hd : ∀ r, SobolevPath a b k r fun t => classicalGradient fun x => frameArray fun j => E t j x)
    {Γ : ℝ → Field X Mat₃ 1}
    (hΓ : ∀ t (ht : t ∈ Icc a b), Γ t = rotational (hg t ht).toSmoothMetric (E t)) (r : ℕ) :
    SobolevPath a b k r fun t => slotArray (Γ t) := by
  refine SobolevPath.pi (V := Mat₃) (f := fun t x K => Γ t x (tupleAxis K)) fun K => ?_
  let M : Mat₃ →L[ℝ] Mat₃ →L[ℝ] Mat₃ := bilinear (LinearMap.mul ℝ Mat₃)
  let c (q : Fin 3) : X →ₗ[ℝ] Mat₃ :=
    { toFun := fun v => Matrix.of fun p b => if b = q then v p else 0
      map_add' := fun v w => by
        ext p b
        change (if b = q then v p + w p else 0) =
          (if b = q then v p else 0) + if b = q then w p else 0
        split <;> simp
      map_smul' := fun c v => by
        ext p b
        change (if b = q then c * v p else 0) = c * if b = q then v p else 0
        split <;> simp }
  have h₁ : SobolevPath a b k r fun t x =>
      (frameArray fun q => christoffel (form (g t)) x (axis (K 0)) (axis q)) := by
    refine (SobolevPath.sum Finset.univ fun q _ => (symbols_path hg hD hi r (K 0) q).linear
      (LinearMap.toContinuousLinearMap (c q))).congr fun t _ => funext fun x => ?_
    ext p b'
    rw [Matrix.sum_apply]
    refine ((Finset.sum_eq_single b' (fun q _ hq => if_neg hq.symm) fun h =>
      absurd (Finset.mem_univ b') h).trans (if_pos rfl)).symm
  have h₂ := SobolevPath.apply₂ M.flip (hb r) h₁
  have h₃ := SobolevPath.apply₂ M (BoundedPath.apply₂ M ((hb r).linear
    (LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap))
      (hG r)) (((hd r).component (K 0)).add h₂)
  refine h₃.congr fun t ht => funext fun x => ?_
  have hK : (tupleAxis K : Fin 1 → X) = tupleAxis fun _ => K 0 :=
    funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl
  rw [hΓ t ht,hK]
  exact rotational_axis (hg t ht) x (hE t ht) (K 0)

end Paths

end Curvature.Coulomb
