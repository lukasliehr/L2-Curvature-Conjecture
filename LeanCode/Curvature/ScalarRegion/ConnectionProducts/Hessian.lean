import Curvature.ScalarRegion.ConnectionProducts.ProductRule

/-!
# The derivative slot in the mixed Hessian

Lemma 124.8 (`st:fm187-1:connection-products`). The first slot of
the inner derivative is one more lower index of the differentiated
tensor. Its correction contributes to both the scalar trace and the
external divergence of the matrix one-form.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor Chart Cap
open Connection (Setting Mat sign D)

variable {r s : ℕ}

def head (a : Slot) (W : Entries Slot r (s+1)) : Entries Slot r s :=
  Matrix.of fun i j => W i (Fin.cons a j)

theorem action_head (a : Slot) (U : Mat) (W : Entries Slot r (s+1)) :
    head a (curvatureAction U W) =
      curvatureAction U (head a W) - ∑ k, U k a • head k W := by
  ext i j
  simp only [head,Matrix.of_apply,curvatureAction_apply,Matrix.sub_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ (n := s),Fin.cons_zero,Fin.cons_succ,
    Fin.update_cons_zero,← Fin.cons_update]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {p : M}
    (C : Setting I g t) (b : Basis Slot ℝ E)
    {Z : Ambient I M r s} {O : Set M}

def w (a : Slot) (Z : Ambient I M r s) (p : M) :=
  head a (array C (localDerivative C.atlas g b Z) p)

def hessian (a d : Slot) (Z : Ambient I M r s) (p : M) :=
  head d (w C b a (localDerivative C.atlas g b Z) p)

def tensorBox (Z : Ambient I M r s) (p : M) :=
  ∑ a, sign a • hessian C b a a Z p

/-- On purely covariant fields this component trace is the intrinsic
trace of the two new slots in the Cartan convention. -/
theorem tensorBox_covariant (U : Ambient I M 0 s) (p : M) :
    tensorBox C b U p = array C (Cartan.wave C.atlas C.metric.toSmoothMetric b U) p := by
  letI := tangent_finite I p
  have he : (Cartan.gram g (C.frame p))⁻¹ = WeylArray.lorentz :=
    Bel.inverse_gram_eq (L := C.metric.flat p) (b := C.frame p) (C.orthonormal p)
  ext i j
  rw [show i = Fin.elim0 from Subsingleton.elim _ _]
  change _ = components (C.frame p) 0 s
    (Cartan.wave C.atlas C.metric.toSmoothMetric b U p) (Fin.elim0,j)
  rw [Cartan.wave_entry,he]
  simp only [WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,zero_mul,Fintype.sum_ite_eq,
    tensorBox,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem first_slots (hz : Cartan.TensorSmoothOn I b Z O) (hp : p ∈ O) (a : Slot) :
    w C b a Z p = dz C a Z p + curvatureAction (C.A a p) (array C Z p) :=
  Matrix.ext fun i j => frame_entries C b hz hp a i j

theorem second_slots (hz : Cartan.TensorSmoothOn I b Z O) (hp : p ∈ O) (a d : Slot) :
    hessian C b a d Z p = matrixD I (C.e a) (w C b d Z) p +
      curvatureAction (C.A a p) (w C b d Z p) - ∑ k, C.A a p k d • w C b k Z p := by
  have hh := hz.derivative C.atlas C.metric.toSmoothMetric
  rw [hessian,first_slots C b hh hp]
  change head d _ = _
  have he (X Y : Entries Slot r (s+1)) : head d (X + Y) = head d X + head d Y := rfl
  rw [he,action_head,← add_sub_assoc]
  rfl

theorem derivative_first (ho : IsOpen O) (hz : Cartan.TensorSmoothOn I b Z O)
    (hp : p ∈ O) (a d : Slot) :
    matrixD I (C.e a) (w C b d Z) p = matrixD I (C.e a) (dz C d Z) p +
      (curvatureAction (matrixD I (C.e a) (C.A d) p) (array C Z p) +
        curvatureAction (C.A d p) (dz C a Z p)) := by
  ext i j
  have he : (fun q => w C b d Z q i j) =ᶠ[𝓝 p]
      fun q => dz C d Z q i j + curvatureAction (C.A d q) (array C Z q) i j :=
    (ho.eventually_mem hp).mono fun _ h => congrArg (fun M => M i j) (first_slots C b hz h d)
  have hc (i' j') : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => array C Z q i' j') p := by
    obtain ⟨_,_,h⟩ := scalar_rep C b hz hp p (mem_extChartAt_source p) i' j'
    exact scalar_differentiable h
  have hd : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => dz C d Z q i j) p := by
    obtain ⟨_,_,h⟩ := scalar_rep C b hz hp p (mem_extChartAt_source p) i j
    exact scalar_D_differentiable C h d
  have ha := action_deriv (U := C.A d) (W := array C Z)
    (fun u v => (C.smooth_A d u v).mdifferentiable p) hc (C.e a p) i j
  change mvfderiv I (fun q => w C b d Z q i j) p (C.e a p) = _
  have hcongr {u v : M → ℝ} (h : u =ᶠ[𝓝 p] v) : mvfderiv I u p = mvfderiv I v p :=
    h.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))
  rw [hcongr he,mvfderiv_fun_add hd ha.1,add_apply,ha.2]
  rfl

def scalarTerm (a : Slot) (Z : Ambient I M r s) (p : M) :=
  matrixD I (C.e a) (dz C a Z) p - ∑ k, C.A a p k a • dz C k Z p

def divergenceTerm (a : Slot) (p : M) :=
  matrixD I (C.e a) (C.A a) p - ∑ k, C.A a p k a • C.A k p

theorem diagonal (ho : IsOpen O) (hz : Cartan.TensorSmoothOn I b Z O)
    (hp : p ∈ O) (a : Slot) :
    hessian C b a a Z p = scalarTerm C a Z p +
      2 • curvatureAction (C.A a p) (dz C a Z p) +
      curvatureAction (divergenceTerm C a p) (array C Z p) +
      curvatureAction (C.A a p) (curvatureAction (C.A a p) (array C Z p)) := by
  have he (U V : Entries Slot r s) : curvatureAction (C.A a p) (U+V) =
      curvatureAction (C.A a p) U + curvatureAction (C.A a p) V :=
    map_add (actionRight (C.A a p)) U V
  have hd : curvatureAction (divergenceTerm C a p) (array C Z p) =
      curvatureAction (matrixD I (C.e a) (C.A a) p) (array C Z p) -
        ∑ k, C.A a p k a • curvatureAction (C.A k p) (array C Z p) := by
    change actionLeft (array C Z p) (divergenceTerm C a p) = _
    rw [divergenceTerm,map_sub,map_sum]
    simp only [map_smul]
    rfl
  rw [second_slots C b hz hp,derivative_first C b ho hz hp,hd,scalarTerm]
  simp only [first_slots C b hz hp,he,smul_add,Finset.sum_add_distrib,two_smul]
  abel

end Curvature.ScalarRegion.ConnectionProducts
