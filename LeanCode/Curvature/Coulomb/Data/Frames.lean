import Curvature.Coulomb.Window.Products
import Curvature.DivCurl.Notation.Components

/-!
# Orthonormal frames, one-forms and the rotational connection

Common notation for the Coulomb frame, first used in `st:fd042-1:acceleration-source`. The
rotational connection of a smooth orthonormal frame is the external one-form
`Γ_{ab}(Y) = g(∇_Y E_b,E_a)` with values in the matrices. The covariant derivative of a field is
computed on the frame by the product rule. The length of a vector field and of its derivative are
the lengths of the metric one-form.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X)
open Observer (OrthoFrame)
open Sequence.Bundle (eval frame frame_ortho)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ} {g : BilinearField I M}

/-- The pairing of smooth vector fields is smooth. -/
theorem pairing_smooth (hg : IsRiemannian I g) {W : Set M} {Y Z : TangentField X M}
    (hY : SmoothOn Y W) (hZ : SmoothOn Z W) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun p => g p (Y p) (Z p)) W := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  letI : IsContMDiffRiemannianBundle I ∞ X (fun x : M => TangentSpace I x) :=
    ⟨hg.bundleMetric.inner,hg.bundleMetric.contMDiff,fun _ _ _ => rfl⟩
  refine (ContMDiffOn.inner_bundle (b := id) (v := Y) (w := Z) hY hZ).congr fun p _ => ?_
  exact (congrArg (fun g' : BilinearField I M => g' p (Y p) (Z p)) hg.bundleMetric_inner).symm

section Forms

/-- The one-form given by linear maps on the tangent spaces. -/
def covector (α : ∀ p : M, TangentSpace I p →ₗ[ℝ] V) : Field M V 1 := fun p =>
  MultilinearMap.ofSubsingleton ℝ (TangentSpace I p) V (0 : Fin 1) (α p)

omit [IsManifold I ∞ M] in
@[simp] theorem covector_apply (α : ∀ p : M, TangentSpace I p →ₗ[ℝ] V) (p : M)
    (v : Fin 1 → TangentSpace I p) : covector α p v = α p (v 0) := rfl

theorem covector_smooth {α : ∀ p : M, TangentSpace I p →ₗ[ℝ] V}
    (h : ∀ W, IsOpen W → ∀ Y : TangentField X M, SmoothOn Y W →
      ContMDiffOn I 𝓘(ℝ, V) ∞ (fun p => α p (Y p)) W) : Smooth (covector α) :=
  ⟨fun W _ ho Y hY p hp => contMDiffWithinAt_section.mpr (h W ho (Y 0) (hY 0) p hp)⟩

/-- Smoothness from the coefficients in a fixed finite family of values. -/
theorem covector_smooth_sum {κ : Type*} [Fintype κ] {α : ∀ p : M, TangentSpace I p →ₗ[ℝ] V}
    (e : κ → V) (c : κ → ∀ p : M, TangentSpace I p → ℝ) (hc : ∀ p v, α p v = ∑ k, c k p v • e k)
    (h : ∀ k W, IsOpen W → ∀ Y : TangentField X M, SmoothOn Y W →
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun p => c k p (Y p)) W) : Smooth (covector α) :=
  covector_smooth fun W ho Y hY => by
    simp only [hc]
    exact contMDiffOn_finsetSum fun k _ => (h k W ho Y hY).smul contMDiffOn_const

/-- Smooth fields take smooth vector fields to smooth functions. -/
theorem Smooth.eval_smooth {U : Field M V i} (hU : Smooth U) {W : Set M} (ho : IsOpen W)
    {Y : Fin i → TangentField X M} (hY : ∀ j, SmoothOn (Y j) W) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (eval U Y) W := fun p hp =>
  contMDiffWithinAt_section.mp (hU.regular W (subset_univ _) ho Y hY p hp)

/-- The covariant derivative on smooth vector fields. -/
theorem Smooth.cov_along (hg : SmoothMetric I g) {U : Field M V i} (hU : Smooth U)
    {W : Set M} (ho : IsOpen W) {p : M} (hp : p ∈ W) (v : TangentSpace I p)
    {Y : Fin i → TangentField X M} (hY : ∀ j, SmoothOn (Y j) W) :
    cov hg U p (Fin.cons v fun j => Y j p) = mvfderiv I (eval U Y) p v -
      ∑ j, U p (update (fun k => Y k p) j (hg.vectorDerivative (Y j) p v)) := by
  have h := Sequence.Bundle.derivative_apply hg (flat M V) (hU.regular.mono (subset_univ W)) ho hp
    v Y hY
  rw [Sequence.Bundle.derivative_restrict hg (flat M V) hU.regular isOpen_univ (mem_univ p)
    (subset_univ W) ho hp,← hU.cov_eq] at h
  exact h

/-- The metric one-form of a vector field. -/
def lower (g : BilinearField I M) (a : TangentField X M) : Field M ℝ 1 :=
  covector fun p => (g p (a p)).toLinearMap

theorem lower_smooth (hg : IsRiemannian I g) {a : TangentField X M} (ha : SmoothOn a univ) :
    Smooth (lower g a) :=
  covector_smooth fun _ _ _ hY => pairing_smooth hg (ha.mono (subset_univ _)) hY

/-- Lowering commutes with the Levi-Civita derivative. -/
theorem cov_lower (hg : IsRiemannian I g) {a : TangentField X M} (ha : SmoothOn a univ) (p : M)
    (v : Fin 2 → TangentSpace I p) : cov hg.toSmoothMetric (lower g a) p v =
      g p (hg.toSmoothMetric.vectorDerivative a p (v 0)) (v 1) := by
  let Y : TangentField X M := Sequence.Bundle.extend p (v 1)
  have hp := mem_chart_source X p
  have ho := (chartAt X p).open_source
  have hY : SmoothOn Y (chartAt X p).source := Sequence.Bundle.extend_smooth _
  have he : Y p = v 1 := Sequence.Bundle.extend_at _
  have h := (lower_smooth hg ha).cov_along hg.toSmoothMetric ho hp (v 0) (Y := fun _ => Y)
    fun _ => hY
  have hv : (Fin.cons (v 0) fun _ : Fin 1 => Y p : Fin 2 → TangentSpace I p) = v := by
    funext j
    fin_cases j
    · rfl
    · exact he
  rw [hv,Fin.sum_univ_one] at h
  have hc := hg.toSmoothMetric.cov_compatible (fun _ => v 0) (p := p)
    ((ha.contMDiffAt univ_mem).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  change mvfderiv I (fun q => g q (a q) (Y q)) p (v 0) = _ at hc
  change _ = mvfderiv I (fun q => g q (a q) (Y q)) p (v 0) -
    g p (a p) (hg.toSmoothMetric.vectorDerivative Y p (v 0)) at h
  rw [h,hc,← he]
  exact add_sub_cancel_right _ _

/-- The length of a tangent vector field. -/
def vectorLength (g : BilinearField I M) (a : TangentField X M) (p : M) : ℝ := √(g p (a p) (a p))

/-- The length of `∇a`, with one covariant and one contravariant slot. -/
def derivativeLength (hg : IsRiemannian I g) (a : TangentField X M) (p : M) : ℝ :=
  √(∑ j, g p (hg.toSmoothMetric.vectorDerivative a p (frame hg p j))
    (hg.toSmoothMetric.vectorDerivative a p (frame hg p j)))

omit [IsManifold I ∞ M] in
theorem square_frame {p : M} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ (TangentSpace I p)} (hb : OrthoFrame (g p).toBilinForm b)
    (v : TangentSpace I p) : g p v v = ∑ k, g p v (b k) ^ 2 := by
  have h := hb.squared v
  have hc (k : ι) : b.repr v k = g p v (b k) := (hb.coord v k).symm
  simp only [hc] at h
  exact h

theorem length_lower (hg : IsRiemannian I g) (a : TangentField X M) (p : M) :
    length hg (lower g a) p = vectorLength g a p := by
  rw [vectorLength,square_frame (frame_ortho hg p),← Real.sqrt_sq (length_nonneg hg _ p),length,
    Sequence.Bundle.length_sq hg (frame_ortho hg p)]
  congr 1
  rw [← (Equiv.funUnique (Fin 1) _).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  rfl

theorem length_cov_lower (hg : IsRiemannian I g) {a : TangentField X M} (ha : SmoothOn a univ)
    (p : M) : length hg (cov hg.toSmoothMetric (lower g a)) p = derivativeLength hg a p := by
  rw [derivativeLength,← Real.sqrt_sq (length_nonneg hg _ p),length,
    Sequence.Bundle.length_sq hg (frame_ortho hg p),DivCurl.sum_tuples_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [square_frame (frame_ortho hg p),← (Equiv.funUnique (Fin 1) _).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs,sq_abs,cov_lower hg ha]
  rfl

end Forms

/-- A smooth orthonormal frame of the tangent bundle. -/
structure Frame (g : BilinearField I M) (E : Fin 3 → TangentField X M) : Prop where
  smooth : ∀ j, SmoothOn (E j) univ
  orthonormal : ∀ p j k, g p (E j p) (E k p) = if j = k then 1 else 0

namespace Frame

variable {E : Fin 3 → TangentField X M} (h : Frame g E)
include h

theorem independent (p : M) : LinearIndependent ℝ fun j => E j p := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have he := congrArg (fun v => g p v (E k p)) hc
  simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,h.orthonormal,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,map_zero,
    _root_.zero_apply] using he

/-- The frame at a point as a basis. -/
def basis (p : M) : Basis (Fin 3) ℝ (TangentSpace I p) :=
  letI : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ X)
  basisOfLinearIndependentOfCardEqFinrank (h.independent p)
    ((Fintype.card_fin 3).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)

theorem basis_apply (p : M) (j : Fin 3) : h.basis p j = E j p := by
  letI : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ X)
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j

theorem ortho (p : M) : OrthoFrame (g p).toBilinForm (h.basis p) := fun j k => by
  change g p (h.basis p j) (h.basis p k) = _
  rw [h.basis_apply,h.basis_apply,h.orthonormal]

theorem expand (p : M) (v : TangentSpace I p) : v = ∑ k, g p v (E k p) • E k p := by
  conv_lhs => rw [← (h.basis p).sum_repr v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.basis_apply,← (h.ortho p).coord v k]
  change g p v (h.basis p k) • _ = _
  rw [h.basis_apply]

end Frame

theorem matrix_sum (A : Mat₃) :
    A = ∑ k : Fin 3 × Fin 3, A k.1 k.2 • Matrix.single k.1 k.2 (1:ℝ) := by
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [Matrix.smul_single,smul_eq_mul,mul_one]

/-- The rotational connection `Γ_{ab}(Y) = g(∇_Y E_b,E_a)` of a frame. -/
def rotational (hg : SmoothMetric I g) (E : Fin 3 → TangentField X M) : Field M Mat₃ 1 :=
  covector fun p =>
    { toFun := fun v => Matrix.of fun a b => g p (hg.vectorDerivative (E b) p v) (E a p)
      map_add' := fun v w => by
        ext a b
        simp only [map_add,_root_.add_apply,Matrix.of_apply,Matrix.add_apply]
      map_smul' := fun c v => by
        ext a b
        simp only [map_smul,_root_.smul_apply,Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply] }

theorem rotational_apply (hg : SmoothMetric I g) (E : Fin 3 → TangentField X M) (p : M)
    (v : Fin 1 → TangentSpace I p) (a b : Fin 3) :
    rotational hg E p v a b = g p (hg.vectorDerivative (E b) p (v 0)) (E a p) := rfl

theorem rotational_smooth (hg : IsRiemannian I g) {E : Fin 3 → TangentField X M}
    (h : Frame g E) : Smooth (rotational hg.toSmoothMetric E) :=
  covector_smooth_sum (fun k : Fin 3 × Fin 3 => Matrix.single k.1 k.2 (1:ℝ))
    (fun k p v => g p (hg.toSmoothMetric.vectorDerivative (E k.2) p v) (E k.1 p))
    (fun _ _ => matrix_sum _) fun k W ho _ hY =>
      pairing_smooth hg (hg.toSmoothMetric.cov_smooth ho hY ((h.smooth k.2).mono (subset_univ W)))
        ((h.smooth k.1).mono (subset_univ W))

/-- The rotational connection has skew values. -/
theorem rotational_skew (hg : IsRiemannian I g) {E : Fin 3 → TangentField X M}
    (h : Frame g E) (p : M) (v : Fin 1 → TangentSpace I p) :
    rotational hg.toSmoothMetric E p v ∈ Skew₃ := by
  rw [mem_skew₃]
  intro a b
  have hd (l : Fin 3) := ((h.smooth l).contMDiffAt univ_mem (x := p)).mdifferentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hc := hg.toSmoothMetric.cov_compatible (fun _ => v 0) (hd a) (hd b)
  have he : (fun q => g q (E a q) (E b q)) = fun _ => if a = b then (1:ℝ) else 0 :=
    funext fun q => h.orthonormal q a b
  have hz : act (fun _ => v 0) (fun q => g q (E a q) (E b q)) p = 0 := by
    rw [he,act,mvfderiv,mfderiv_const]
    rfl
  rw [hz,hg.symm p (E a p)] at hc
  exact eq_neg_of_add_eq_zero_left hc.symm

end Curvature.Coulomb
