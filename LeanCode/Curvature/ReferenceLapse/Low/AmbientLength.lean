import Curvature.Green.LogLapse.Basic
import Curvature.Introduction.Size.Norm
import Curvature.ReferenceLapse.Low.Ambient

/-!
# The length of the ambient derivative of the second form

For `st:reference-lapse:low:estimates`. In the observer basis formed by T and an orthonormal frame
of the leaf the square sum of `𝐃k` splits into its blocks. With `1/2 ≤ n` this gives
`|𝐃k| ≤ |∇k| + 2|∇²n| + |Ric| + 2|k|² + 4|k||∇n|` at every point of every leaf.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse

section Algebra

variable {k H R : Fin 3 → Fin 3 → ℝ} {A : Fin 3 → ℝ} {m κ P r α δ : ℝ}

/-- Cauchy's inequality for a vector times a matrix. -/
theorem vector_square (hk : ∑ i, ∑ j, k i j ^ 2 = κ ^ 2) (hA : ∑ j, A j ^ 2 = α ^ 2) :
    ∑ l, (∑ j, A j * k j l) ^ 2 ≤ α ^ 2 * κ ^ 2 := by
  calc
    _ ≤ ∑ l, (∑ j, A j ^ 2) * ∑ j, k j l ^ 2 :=
      Finset.sum_le_sum fun l _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = α ^ 2 * κ ^ 2 := by rw [← Finset.mul_sum,Finset.sum_comm,hA,hk]

/-- Cauchy's inequality for the square of a matrix. -/
theorem matrix_square (hk : ∑ i, ∑ j, k i j ^ 2 = κ ^ 2) :
    ∑ i, ∑ l, (∑ j, k i j * k j l) ^ 2 ≤ κ ^ 4 := by
  calc
    _ ≤ ∑ i, ∑ l, (∑ j, k i j ^ 2) * ∑ j, k j l ^ 2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun l _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ j, k i j ^ 2) * ∑ l, ∑ j, k j l ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = κ ^ 4 := by
      rw [Finset.sum_comm (f := fun l j => k j l ^ 2),hk]
      ring

/-- The triangle inequality for two matrices. -/
theorem matrix_sum (hH : ∑ i, ∑ j, H i j ^ 2 = P ^ 2) (hR : ∑ i, ∑ j, R i j ^ 2 = r ^ 2)
    (P₀ : 0 ≤ P) (r₀ : 0 ≤ r) (hm : |m| ≤ 2) :
    ∑ i, ∑ j, (-(m * H i j) + R i j) ^ 2 ≤ (2 * P + r) ^ 2 := by
  have hc : |∑ i, ∑ j, H i j * R i j| ≤ P * r := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg P₀ r₀)
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ij : Fin 3 × Fin 3 => H ij.1 ij.2)
      fun ij => R ij.1 ij.2
    simp only [Fintype.sum_prod_type] at h
    rw [hH,hR] at h
    exact h.trans_eq (mul_pow _ _ _).symm
  have he : ∑ i, ∑ j, (-(m * H i j) + R i j) ^ 2 =
      m ^ 2 * P ^ 2 - 2 * m * (∑ i, ∑ j, H i j * R i j) + r ^ 2 := by
    rw [← hH,← hR]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₁ : -(2 * m * ∑ i, ∑ j, H i j * R i j) ≤ 2 * (2 * (P * r)) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,abs_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hm hc (abs_nonneg _) zero_le_two) zero_le_two
  have h₂ : m ^ 2 * P ^ 2 ≤ 4 * P ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [sq_abs m,hm,abs_nonneg m]) (sq_nonneg P)
  rw [he]
  nlinarith only [h₁,h₂]

/-- The bound for a length whose square is the sum of the blocks of `𝐃k`. -/
theorem block_sum {y : ℝ} {a : Fin 4 → Fin 4 → Fin 4 → ℝ} {d : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (h₀ : ∀ u v w, a u.succ v.succ w.succ = d u v w)
    (h₁ : ∀ u w, a u.succ 0 w.succ = ∑ j, k u j * k j w)
    (h₂ : ∀ u v, a u.succ v.succ 0 = ∑ j, k u j * k j v)
    (h₃ : ∀ v w, a 0 v.succ w.succ = -(m * H v w) + R v w)
    (h₄ : ∀ w, a 0 0 w.succ = -(m * ∑ j, A j * k j w))
    (h₅ : ∀ v, a 0 v.succ 0 = -(m * ∑ j, A j * k j v))
    (h₆ : ∀ i, a i 0 0 = 0) (hy : y ^ 2 = ∑ i, ∑ j, ∑ l, a i j l ^ 2)
    (hd : ∑ u, ∑ v, ∑ w, d u v w ^ 2 = δ ^ 2) (hk : ∑ i, ∑ j, k i j ^ 2 = κ ^ 2)
    (hH : ∑ i, ∑ j, H i j ^ 2 = P ^ 2) (hR : ∑ i, ∑ j, R i j ^ 2 = r ^ 2)
    (hA : ∑ j, A j ^ 2 = α ^ 2) (δ₀ : 0 ≤ δ) (κ₀ : 0 ≤ κ) (P₀ : 0 ≤ P) (r₀ : 0 ≤ r)
    (α₀ : 0 ≤ α) (hm : |m| ≤ 2) :
    y ≤ δ + 2 * P + r + 2 * κ ^ 2 + 4 * κ * α := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h₇ : ∑ w, (-(m * ∑ j, A j * k j w)) ^ 2 ≤ 4 * (α ^ 2 * κ ^ 2) := by
    calc
      _ = m ^ 2 * ∑ w, (∑ j, A j * k j w) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ 4 * (α ^ 2 * κ ^ 2) := mul_le_mul (by nlinarith only [sq_abs m,hm,abs_nonneg m])
        (vector_square hk hA) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have h₈ := matrix_square hk
  have h₉ := matrix_sum hH hR P₀ r₀ hm
  have he : ∑ i, ∑ j, ∑ l, a i j l ^ 2 = 2 * (∑ w, (-(m * ∑ j, A j * k j w)) ^ 2) +
      (∑ v, ∑ w, (-(m * H v w) + R v w) ^ 2) + 2 * (∑ i, ∑ l, (∑ j, k i j * k j l) ^ 2) +
        δ ^ 2 := by
    rw [← hd]
    simp only [Fin.sum_univ_succ (n := 3),h₀,h₁,h₂,h₃,h₄,h₅,h₆,Finset.sum_add_distrib]
    ring
  have hs : 0 ≤ κ ^ 2 := sq_nonneg κ
  rw [hy,he]
  have h : 0 ≤ δ * (2 * P + r) + δ * (2 * κ ^ 2) + δ * (4 * κ * α) + (2 * P + r) * (2 * κ ^ 2) +
      (2 * P + r) * (4 * κ * α) + 2 * κ ^ 2 * (4 * κ * α) := by positivity
  nlinarith only [h₇,h₈,h₉,h,sq_nonneg (κ * α),sq_nonneg (κ ^ 2)]

end Algebra

open Atlas (coefficients_apply differential coordinateBasis vectorCoords_apply)
open Chart (Form Lin)
open Green.LogLapse (K dK R P)
open Harmonic (X)
open NormalEquation (Extends Represents second sharp extension_at smooth_lapse smooth_second)
open NormalFoliation (k slice space extendedD)
open Observer (OrthoFrame)
open Optical.AngularGeometry (NormalSlab)
open Optical.AngularGeometry.NormalSlab
open Optical.ClosedData (coords)
open Optical.Slab (side)
open Tensor (evaluate ofFormField)

local notation "I" => 𝓘(ℝ,X)

section Trilinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]

/-- The derivative of the second form of a slice as a trilinear function of its slots. -/
def slotThree (s : Hypersurface.Slice X F) (y : X) (L : V →ₗ[ℝ] X) :
    MultilinearMap ℝ (fun _ : Fin 3 => V) ℝ where
  toFun m := s.db y (L (m 0)) (L (m 1)) (L (m 2))
  map_update_add' := by
    intro inst m i a b
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;> simp [Hypersurface.Slice.db] <;> ring
  map_update_smul' := by
    intro inst m i c a
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;> simp [Hypersurface.Slice.db] <;> ring

theorem slotThree_apply (s : Hypersurface.Slice X F) (y : X) (L : V →ₗ[ℝ] X) (m : Fin 3 → V) :
    slotThree s y L m = s.db y (L (m 0)) (L (m 1)) (L (m 2)) := rfl

end Trilinear

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] {t : ℝ} {x : M}

/-- The intrinsic derivative of the second form on arbitrary vectors, read in a block. -/
theorem derivative_block {G Q : BilinearField I M} {χ : OpenPartialHomeomorph M X}
    {U : Set (ℝ × X)} {n : ℝ × X → ℝ} {h : ℝ × X → Form X} {g : ℝ × X → Form (ℝ × X)}
    (r : Represents n h g χ t G Q x) (hG : IsRiemannian I G)
    (hQ : Tensor.RegularOn Initial.basis ∞ (ofFormField Q) univ)
    (B : NormalFoliation.Block U n h g) (hz : (t,χ x) ∈ U) (m : Fin 3 → TangentSpace I x) :
    evaluate Fin.elim0 m
        (Tensor.covariantDerivative Initial.basis hG.toSmoothMetric (ofFormField Q) x) =
      (B.hypersurface t).db (χ x) (differential r.atlas r.source (m 0))
        (differential r.atlas r.source (m 1)) (differential r.atlas r.source (m 2)) := by
  letI := tangent_finite I x
  let b := coordinateBasis r.atlas r.source Initial.basis
  let T := Tensor.covariantDerivative Initial.basis hG.toSmoothMetric (ofFormField Q) x
  let L : TangentSpace I x →ₗ[ℝ] X := (differential r.atlas r.source).toLinearEquiv.toLinearMap
  have he : Tensor.covariantEquiv _ 3 T = slotThree (B.hypersurface t) (χ x) L := by
    refine Basis.ext_multilinear (fun _ => b) fun v => ?_
    have hb (i : Fin 3) : L (b i) = Initial.basis i :=
      (differential r.atlas r.source).apply_symm_apply _
    rw [Tensor.covariant_apply _ Fin.elim0,slotThree_apply,hb,hb,hb]
    have hv := r.derivative_entry hG hQ B hz (v 0) (v 1) (v 2)
    rw [Tensor.components_eq_evaluate] at hv
    refine Eq.trans ?_ hv
    congr 1
    refine congrArg₂ (fun a c => evaluate a c) (funext fun i => i.elim0) (funext fun i => ?_)
    fin_cases i <;> rfl
  exact (Tensor.covariant_apply T Fin.elim0 m).symm.trans (congrArg (· m) he)

section Frame

variable {G : BilinearField I M} (hG : IsRiemannian I G) {c : Basis (Fin 3) ℝ (TangentSpace I x)}
    (hc : OrthoFrame (G x).toBilinForm c)
include hc

/-- The length of a tensor with two slots in an orthonormal frame. -/
theorem square_two (T : Tensor (TangentSpace I x) 0 2) :
    hG.tensorNorm T ^ 2 = ∑ i, ∑ j, evaluate Fin.elim0 ![c i,c j] T ^ 2 := by
  rw [hG.covariant_square_ortho c hc,DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_unique,Tensor.components_eq_evaluate]
  refine congrArg (fun a => a ^ 2) ?_
  refine congrArg₂ (fun a b => evaluate a b T) (funext fun i => i.elim0) (funext fun l => ?_)
  fin_cases l <;> rfl

theorem square_three (T : Tensor (TangentSpace I x) 0 3) :
    hG.tensorNorm T ^ 2 = ∑ i, ∑ j, ∑ l, evaluate Fin.elim0 ![c i,c j,c l] T ^ 2 := by
  rw [hG.covariant_square_ortho c hc,DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_unique,Tensor.components_eq_evaluate]
  refine congrArg (fun a => a ^ 2) ?_
  refine congrArg₂ (fun a b => evaluate a b T) (funext fun i => i.elim0) (funext fun l => ?_)
  fin_cases l <;> rfl

omit [IsManifold I ∞ M] in
/-- The expansion of a form in its left slot. -/
theorem frame_expand (Q : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (u v : TangentSpace I x) : Q u v = ∑ j, G x u (c j) * Q (c j) v := by
  conv_lhs => rw [← c.sum_repr u]
  rw [map_sum,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_apply,smul_eq_mul,← hc.coord]
  rfl

end Frame

/-- A form field on two vectors. -/
theorem form_evaluate (Q : BilinearField I M) (u v : TangentSpace I x) :
    evaluate Fin.elim0 ![u,v] (ofFormField Q x) = Q x u v := by
  letI := tangent_finite I x
  rw [ofFormField,Tensor.ofBilinear_apply]
  rfl

/-- The Ricci tensor on two vectors. -/
theorem ricci_evaluate {G : BilinearField I M} (hG : SmoothMetric I G) (u v : TangentSpace I x) :
    evaluate Fin.elim0 ![u,v] (hG.ricciJetTensor 0 x) = hG.ricciValue x u v := by
  letI := tangent_finite I x
  rw [← Tensor.covariant_apply,SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply]
  rfl

section Blocks

variable {G Q : BilinearField I M} {χ : OpenPartialHomeomorph M X} {U : Set (ℝ × X)}
    {n : ℝ × X → ℝ} {h : ℝ × X → Form X} {g : ℝ × X → Form (ℝ × X)}
    (r : Represents n h g χ t G Q x) (hG : IsRiemannian I G) (B : NormalFoliation.Block U n h g)
    (hz : (t,χ x) ∈ U) {c : Basis (Fin 3) ℝ (TangentSpace I x)}
    (hc : OrthoFrame (G x).toBilinForm c)
include r hG B hz hc

/-- The square of the second form in an orthonormal frame. -/
theorem square_block (u v : Fin 3) : NormalFoliation.square h (k n g) (t,χ x)
    (differential r.atlas r.source (c u)) (differential r.atlas r.source (c v)) =
      ∑ j, Q x (c u) (c j) * Q x (c j) (c v) := by
  rw [← B.shape_square hz,r.shape_eq hG B hz,r.second_apply,frame_expand hc (Q x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ : G x (sharp G Q x (c u)) (c j) = Q x (c u) (c j) :=
    DFunLike.congr_fun ((hG.toSmoothMetric.invertible x).self_apply_inverse _) (c j)
  exact congrArg (· * _) h₁

/-- The second form on the gradient of a function. -/
theorem gradient_block {f : M → ℝ} {F : ℝ × X → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (hF : ContDiffOn ℝ ∞ F U) (he : slice F t =ᶠ[𝓝 (χ x)] f ∘ χ.symm) (v : Fin 3) :
    k n g (t,χ x) (NormalFoliation.grad h F (t,χ x)) (differential r.atlas r.source (c v)) =
      ∑ j, mvfderiv I f x (c j) * Q x (c j) (c v) := by
  have hgrad : NormalFoliation.grad h F (t,χ x) =
      differential r.atlas r.source (gradient I G f x) :=
    (r.gradient_eq hG B hz hf hF he).eq_of_nhds.trans (vectorCoords_apply r.atlas r.source _)
  rw [hgrad,r.second_apply,frame_expand hc (Q x)]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (· * _) (hG.toSmoothMetric.gradient_pairing f x (c j))

end Blocks

variable {D : NormalSlab J X M}

omit [IsManifold I ∞ M] in
/-- The square sum of `𝐃k` in an observer basis. -/
theorem ambient_total (ht : t ∈ J.carrier) (x : M) {b : Basis (Fin 4) ℝ (ℝ × X)}
    (hb : OrthoFrame (Optical.PhaseSlab.observer D (t,x)).toBilinForm b) :
    ambientLength D (t,x) ^ 2 =
      ∑ i, ∑ j, ∑ l, ambientDerivative D (t,x) ![b i,b j,b l] ^ 2 := by
  rw [ambientLength,Optical.PhaseSlab.size_sq D (p := (t,x)) ht hb,DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_unique,Real.norm_eq_abs,sq_abs]
  refine congrArg (fun a => a ^ 2) (congrArg _ (funext fun a => ?_))
  fin_cases a <;> rfl

/-- The length of `𝐃k` at a point of a leaf with `1/2 ≤ n`, the included endpoints too. -/
theorem ambient_length_le (hv : D.Vacuum) (hm : D.Maximal) (ht : t ∈ J.carrier) (x : M)
    (hn : 1/2 ≤ D.n (t,x)) : ambientLength D (t,x) ≤
      dK (D.riemannian t ht) (ofFormField (second D t)) x +
        2 * P (D.riemannian t ht) (NormalEquation.lapse D t) x + R (D.riemannian t ht) x +
          2 * K (D.riemannian t ht) (ofFormField (second D t)) x ^ 2 +
            4 * K (D.riemannian t ht) (ofFormField (second D t)) x *
              (D.riemannian t ht).differentialNorm (NormalEquation.lapse D t) x := by
  letI := tangent_finite I x
  have hG := D.riemannian t ht
  have hx := mem_chart_source X x
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht
    (chart_mem_maximalAtlas («I» := I) (n := ∞) x) hx
  have hz' : (t,chartAt X x x) ∈ side J.carrier X ∩ W := ⟨⟨ht,mem_univ _⟩,hz⟩
  have r : Represents n h g (chartAt X x) t (D.h t) (second D t) x := e.represents ht hx hz
  have B := e.block
  have hl := e.lapse_slice ht hz
  let L := differential e.atlas hx
  obtain ⟨c,hc⟩ : ∃ c : Basis (Fin 3) ℝ (TangentSpace I x),
      OrthoFrame (D.h t x).toBilinForm c := Optical.PhaseSlab.exists_slice_frame D (p := (t,x)) ht
  obtain ⟨b,b₀,b₁,hb⟩ := Optical.PhaseSlab.adapted_frame D (p := (t,x)) ht hc
  have hnn : n (t,chartAt X x x) = D.n (t,x) :=
    hl.eq_of_nhds.trans (congrArg (NormalEquation.lapse D t) ((chartAt X x).left_inv hx))
  have fT : frame (chartAt X x) (t,x) (b 0) = NormalFoliation.normal n (t,chartAt X x x) := by
    rw [b₀,Optical.AngularGeometry.PositivePhase.frame_T e.atlas hx,
      NormalFoliation.normal,TIn,e.lapse hz',NormalFoliation.time,Prod.smul_mk,smul_zero,
      smul_eq_mul,mul_one]
    rfl
  have fS (i : Fin 3) : frame (chartAt X x) (t,x) (b i.succ) = space (L (c i)) := by
    rw [b₁]
    rfl
  have hm₂ : |(n (t,chartAt X x x))⁻¹| ≤ 2 := by
    rw [hnn,abs_of_pos (inv_pos.mpr (one_half_pos.trans_le hn))]
    exact (inv_anti₀ one_half_pos hn).trans_eq (by norm_num)
  have value (i j l : Fin 4) : ambientDerivative D (t,x) ![b i,b j,b l] =
      extendedD n g (t,chartAt X x x) (frame (chartAt X x) (t,x) (b i))
        (frame (chartAt X x) (t,x) (b j)) (frame (chartAt X x) (t,x) (b l)) :=
    ambient_block (p := (t,x)) e ht hx hz _
  have K₀ : 0 ≤ K hG (ofFormField (second D t)) x := Real.sqrt_nonneg _
  have D₀ : 0 ≤ dK hG (ofFormField (second D t)) x := Real.sqrt_nonneg _
  have P₀ : 0 ≤ P hG (NormalEquation.lapse D t) x := Real.sqrt_nonneg _
  have R₀ : 0 ≤ R hG x := Real.sqrt_nonneg _
  have z₀ := hG.differentialNorm_nonneg (NormalEquation.lapse D t) x
  refine block_sum (a := fun i j l => ambientDerivative D (t,x) ![b i,b j,b l])
    (k := fun u v => second D t x (c u) (c v))
    (A := fun j => mvfderiv I (NormalEquation.lapse D t) x (c j))
    (m := (n (t,chartAt X x x))⁻¹)
    (H := fun u v => NormalFoliation.hessian h n (t,chartAt X x x) (L (c u)) (L (c v)))
    (R := fun u v => Chart.ricci (slice h t) (chartAt X x x) (L (c u)) (L (c v)))
    (d := fun u v w => (B.hypersurface t).db (chartAt X x x) (L (c u)) (L (c v)) (L (c w)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (ambient_total ht x hb) ?_ ?_ ?_ ?_ ?_ D₀ K₀ P₀ R₀ z₀ hm₂
  · intro u v w
    rw [value,fS,fS,fS]
    exact B.extended_space hz _ _ _
  · intro u w
    rw [value,fS,fT,fS,B.extended_space_left hz]
    exact square_block r hG B hz hc u w
  · intro u v
    rw [value,fS,fS,fT,B.extended_space_right hz]
    exact square_block r hG B hz hc u v
  · intro v w
    rw [value,fT,fS,fS]
    exact B.extended_normal hz (e.ricci_on hv hz') (e.mean_zero hm hz') _ _
  · intro w
    rw [value,fT,fS,B.extended_normal_left hz]
    exact congrArg (fun a => -(_ * a))
      (gradient_block r hG B hz hc (smooth_lapse ht) B.lapse hl w)
  · intro v
    rw [value,fT,fS,B.extended_normal_right hz]
    exact congrArg (fun a => -(_ * a))
      (gradient_block r hG B hz hc (smooth_lapse ht) B.lapse hl v)
  · intro i
    rw [value,fT]
    exact NormalFoliation.Block.extended_zero _
  · refine Eq.trans ?_ (square_three hG hc _).symm
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => congrArg (fun a => a ^ 2) ?_
    exact (derivative_block r hG (smooth_second ht) B hz ![c u,c v,c w]).symm
  · refine Eq.trans ?_ (square_two hG hc _).symm
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      congrArg (fun a => a ^ 2) (form_evaluate (second D t) (c u) (c v)).symm
  · refine Eq.trans ?_ (square_two hG hc _).symm
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      congrArg (fun a => a ^ 2)
        (r.hessian_eq hG B hz (smooth_lapse ht) B.lapse hl (c u) (c v)).symm
  · refine Eq.trans ?_ (square_two hG hc _).symm
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      congrArg (fun a => a ^ 2) ((ricci_evaluate hG.toSmoothMetric _ _).trans
        (r.ricci_eq hG.toSmoothMetric (c u) (c v))).symm
  · exact (DivCurl.differentialNorm_sq hG (NormalEquation.lapse D t) ⟨c,hc⟩).symm

end Curvature.ReferenceLapse
