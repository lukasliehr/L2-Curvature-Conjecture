import Curvature.Optical.Planar.Graph
import Curvature.Optical.Planar.Weak.Classical

/-!
# Coordinate lists and frame lists

For `st:fm095-1:leaf-slices` the transition between the coordinate basis and
an orthonormal frame has entries of size at most `√K` in both directions, by
(P1) alone. The fibre norm is therefore equivalent to the coordinate norm of
a tensor. In coordinates a row of the covariant gradient is the partial
derivative corrected by a matrix with smooth entries.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.LeafSlices

open Sharp (X)
open Sharp.Frame
open Sobolev (axis)
open Heat.Plane (Comparable)
open Tensor (transition)

variable {K : ℝ} {M : ℝ≥0∞} {p q : ℕ}

theorem basis_axis (i : Fin 2) : basis i = axis i := by simp [basis,axis]

theorem list_norm_le {r : ℕ} (v : ListSpace r) {b : ℝ} (hb : 0 ≤ b) (h : ∀ w, ‖v w‖ ≤ b) :
    ‖v‖ ≤ 2 ^ r * b := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ w, ‖v w‖ ^ 2 ≤ ∑ _w : Word r, b ^ 2 :=
        Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (h w) 2
    _ = 2 ^ r * b ^ 2 := by
      rw [Finset.sum_const,Finset.card_univ,word_count,nsmul_eq_mul]
      push_cast
      ring
    _ ≤ (2 ^ r * b) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)

theorem change_bound {b c : Basis₂} {a : ℝ} (ha : 0 ≤ a)
    (h₁ : ∀ i j, |transition b c i j| ≤ a) (h₂ : ∀ i j, |transition c b i j| ≤ a)
    (U : Tensor X p q) :
    ‖components c p q U‖ ≤ (4 * a) ^ (p+q) * ‖components b p q U‖ := by
  have hn := norm_nonneg (components b p q U)
  have hw (w : Word (p+q)) : ‖components c p q U w‖ ≤
      (2 * a) ^ (p+q) * ‖components b p q U‖ := by
    obtain ⟨⟨I,J⟩,rfl⟩ := (words p q).surjective w
    change ‖components c p q U (Fin.append I J)‖ ≤ _
    rw [components_append,Tensor.components_transition b c]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ I' : Word p, ‖∑ J' : Word q, (∏ i, transition b c (I i) (I' i)) *
          (∏ j, transition c b (J' j) (J j)) * Tensor.components b p q U (I',J')‖
        ≤ ∑ _I' : Word p, ∑ _J' : Word q, a ^ p * a ^ q * ‖components b p q U‖ := by
          refine Finset.sum_le_sum fun I' _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun J' _ => ?_)
          rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Finset.abs_prod,Finset.abs_prod]
          refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_
            (norm_nonneg _) (by positivity)
          · refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => h₁ _ _).trans_eq ?_
            rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
          · refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => h₂ _ _).trans_eq ?_
            rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
          · rw [← components_append]
            exact PiLp.norm_apply_le _ _
      _ = (2 * a) ^ (p+q) * ‖components b p q U‖ := by
          rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,word_count,
            word_count,nsmul_eq_mul,nsmul_eq_mul]
          push_cast
          ring
  refine (list_norm_le _ (by positivity) hw).trans_eq ?_
  rw [← mul_assoc,← mul_pow]
  ring

/-- The constant comparing coordinate and frame lists. -/
def listCost (K : ℝ) (r : ℕ) := (4 * √K) ^ r

theorem listCost_nonneg (K : ℝ) (r : ℕ) : 0 ≤ listCost K r := by unfold listCost; positivity

theorem transition_bounds (L : Leaf K M) (x : X) (i j : Fin 2) :
    |transition (L.e x) basis i j| ≤ √K ∧ |transition basis (L.e x) i j| ≤ √K := by
  have hK := L.P.pos
  constructor
  · rw [Tensor.transition_apply]
    have h₁ : |basis.dualBasis i (L.e x j)| ≤ ‖L.e x j‖ := by
      rw [Basis.dualBasis_apply]
      exact PiLp.norm_apply_le (L.e x j) i
    refine h₁.trans (Real.le_sqrt_of_sq_le ?_)
    have h := (L.P.bounds x (L.e x j)).1
    rw [L.ortho,if_pos rfl,inv_mul_le_iff₀ hK,mul_one] at h
    exact h
  · rw [Tensor.transition_apply,Basis.dualBasis_apply]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    have h := (L.orthogonal x).squared (basis j)
    have hb := (L.P.bounds x (basis j)).2
    rw [basis_axis,Sobolev.norm_axis,one_pow,mul_one,← basis_axis] at hb
    refine le_trans ?_ (h.symm.le.trans hb)
    exact Finset.single_le_sum (f := fun k => ((L.e x).repr (basis j) k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem frame_bounds (L : Leaf K M) (x : X) (U : Tensor X p q) :
    ‖components (L.e x) p q U‖ ≤ listCost K (p+q) * ‖components basis p q U‖ ∧
    ‖components basis p q U‖ ≤ listCost K (p+q) * ‖components (L.e x) p q U‖ :=
  ⟨change_bound (Real.sqrt_nonneg K) (fun i j => (transition_bounds L x i j).2)
      (fun i j => (transition_bounds L x i j).1) U,
    change_bound (Real.sqrt_nonneg K) (fun i j => (transition_bounds L x i j).1)
      (fun i j => (transition_bounds L x i j).2) U⟩

/-- The fibre norm and the coordinate norm are equivalent, by (P1) alone. -/
theorem fibre_bounds (P : Comparable K) (x : X) (U : Tensor X p q) :
    Tensor.metricNorm (P.riemannian.flat x) U ≤ listCost K (p+q) * ‖components basis p q U‖ ∧
    ‖components basis p q U‖ ≤ listCost K (p+q) * Tensor.metricNorm (P.riemannian.flat x) U := by
  have he : Tensor.metricNorm (P.riemannian.flat x) U =
      ‖components ((metricLeaf P).e x) p q U‖ := (metricLeaf P).length_eq x U
  rw [he]
  exact frame_bounds (metricLeaf P) x U

/-- The connection matrix of the coordinate direction `i` on lists. -/
def slotMatrix (P : Comparable K) (p q : ℕ) (x : X) (i : Fin 2) :
    ListSpace (p+q) →L[ℝ] ListSpace (p+q) :=
  LinearMap.toContinuousLinearMap ((components basis p q).toLinearMap ∘ₗ
    action (Spatial.gamma P x (basis i)) p q ∘ₗ (components basis p q).symm.toLinearMap)

theorem slotMatrix_apply (P : Comparable K) (x : X) (i : Fin 2) (U : Tensor X p q) :
    slotMatrix P p q x i (components basis p q U) =
      components basis p q (action (Spatial.gamma P x (basis i)) p q U) := by
  change components basis p q (action _ p q ((components basis p q).symm
    (components basis p q U))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem slotMatrix_entry (P : Comparable K) (x : X) (i : Fin 2) (v : ListSpace (p+q))
    (I : Word p) (J : Word q) :
    slotMatrix P p q x i v (Fin.append I J) =
      (∑ l, ∑ k, Spatial.gamma P x (basis i) (I l) k *
        v (Fin.append (Function.update I l k) J)) -
      ∑ l, ∑ k, Spatial.gamma P x (basis i) k (J l) *
        v (Fin.append I (Function.update J l k)) := by
  obtain ⟨U,rfl⟩ := (components basis p q).surjective v
  rw [slotMatrix_apply,components_append,action_apply]
  simp only [components_append]

/-- Joint continuity of the matrices follows from that of the connection. -/
theorem slotMatrix_continuous {E : Type*} [TopologicalSpace E] {s : Set E}
    {P : E → Comparable K} {y : E → X} {i : Fin 2}
    (h : ∀ a b, ContinuousOn (fun z => Spatial.gamma (P z) (y z) (basis i) a b) s) :
    ContinuousOn (fun z => slotMatrix (P z) p q (y z) i) s := by
  refine continuousOn_clm_apply.mpr fun v => ?_
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun w => ?_)
  obtain ⟨⟨I,J⟩,rfl⟩ := (words p q).surjective w
  change ContinuousOn (fun z => slotMatrix (P z) p q (y z) i v (Fin.append I J)) s
  simp only [slotMatrix_entry]
  exact (continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
    (h _ _).mul continuousOn_const).sub (continuousOn_finsetSum _ fun _ _ =>
      continuousOn_finsetSum _ fun _ _ => (h _ _).mul continuousOn_const)

/-- A row of the covariant gradient of a smooth tensor in coordinates. -/
theorem gradient_row (P : Comparable K) {g : X → ListSpace (p+q)} (hg : ContDiff ℝ ∞ g)
    (x : X) (i : Fin 2) :
    components basis p q (slot (spatialGradient P fun y => (components basis p q).symm (g y)) i x) =
      fderiv ℝ g x (axis i) + slotMatrix P p q x i (g x) := by
  let F : X → Tensor X p q := fun y => (components basis p q).symm (g y)
  have hF (y) : components basis p q (F y) = g y := LinearEquiv.apply_symm_apply _ _
  rw [← hF x,slotMatrix_apply]
  apply PiLp.ext
  intro w
  obtain ⟨⟨I,J⟩,rfl⟩ := (words p q).surjective w
  change components basis p q (slot (spatialGradient P F) i x) (Fin.append I J) =
    fderiv ℝ g x (axis i) (Fin.append I J) +
      components basis p q (action (Spatial.gamma P x (basis i)) p q (F x)) (Fin.append I J)
  rw [components_append,components_append]
  have h := spatial_component P F x i I J
  rw [map_sub,Pi.sub_apply,sub_eq_iff_eq_add] at h
  have hs : slot (spatialGradient P F) i x =
      Tensor.insert 0 (basis i) (spatialGradient P F x) := by rw [basis_axis]; rfl
  rw [hs,h,← basis_axis]
  congr 1
  have he : (fun y => Tensor.components basis p q (F y) (I,J)) = fun y => g y (Fin.append I J) := by
    funext y
    rw [← hF y,components_append]
  rw [he]
  let e : ListSpace (p+q) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.append I J)
  have hd := e.hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun A => A (basis i)) hd.fderiv

end Curvature.Optical.Planar.LeafSlices
