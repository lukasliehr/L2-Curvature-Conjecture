import Curvature.Geometry.Current.Curvature

/-!
# Independence of the normal frame

Diagonal sums of bilinear maps, ordered square sums, and the curvature contraction
are unchanged when an orthonormal basis is replaced by another one.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Current

open Observer

variable {ι κ ν T V W : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {g : LinearMap.BilinForm ℝ T} {b : Basis ι ℝ T} {c : Basis κ ℝ T}

theorem norm_sum_invariant (hb : OrthoFrame g b) (hc : OrthoFrame g c)
    (L : T →ₗ[ℝ] W) : (∑ i, ‖L (b i)‖ ^ 2) = ∑ j, ‖L (c j)‖ ^ 2 := by
  let A : LinearMap.BilinForm ℝ T := LinearMap.mk₂ ℝ
    (fun u v => ⟪L u, L v⟫)
    (by intros; simp [inner_add_left]) (by intros; simp [inner_smul_left])
    (by intros; simp [inner_add_right]) (by intros; simp [inner_smul_right])
  simp_rw [← real_inner_self_eq_norm_sq]
  exact sum_diagonal hb hc A

theorem norm_double_sum_invariant (hb : OrthoFrame g b) (hc : OrthoFrame g c)
    (P : T →ₗ[ℝ] T →ₗ[ℝ] W) :
    (∑ i, ∑ j, ‖P (b i) (b j)‖ ^ 2) = ∑ i, ∑ j, ‖P (c i) (c j)‖ ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ‖P (b i) (c j)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => norm_sum_invariant hb hc (P (b i))
    _ = _ := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => norm_sum_invariant hb hc (P.flip (c j))

theorem pairLength_invariant (hb : OrthoFrame g b) (hc : OrthoFrame g c)
    (P : T →ₗ[ℝ] T →ₗ[ℝ] W) :
    pairLength (fun i j => P (b i) (b j)) = pairLength (fun i j => P (c i) (c j)) :=
  congrArg Real.sqrt (norm_double_sum_invariant hb hc P)

theorem trace_invariant (hb : OrthoFrame g b) (hc : OrthoFrame g c)
    (P : T →ₗ[ℝ] T →ₗ[ℝ] W) :
    tracePart (fun i j => P (b i) (b j)) = tracePart (fun i j => P (c i) (c j)) := by
  apply ext_inner_left ℝ
  intro w
  rw [tracePart, tracePart, inner_sum, inner_sum]
  let A : LinearMap.BilinForm ℝ T := LinearMap.mk₂ ℝ
    (fun u v => ⟪w, P u v⟫)
    (by intros; simp [inner_add_right]) (by intros; simp [inner_smul_right])
    (by intros; simp [inner_add_right]) (by intros; simp [inner_smul_right])
  exact sum_diagonal hb hc A

theorem principal_invariant (hb : OrthoFrame g b) (hc : OrthoFrame g c)
    (P : T →ₗ[ℝ] T →ₗ[ℝ] W) :
    principal (fun i j => P (b i) (b j)) = principal (fun i j => P (c i) (c j)) := by
  unfold principal
  have H := pairLength_invariant hb hc (P - P.flip)
  change pairLength (alternating (fun i j => P (b i) (b j))) =
    pairLength (alternating (fun i j => P (c i) (c j))) at H
  rw [pairLength_invariant hb hc P, trace_invariant hb hc P, H]

theorem mapLength_invariant (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ V)
    (F : V →ₗ[ℝ] W) : mapLength b F = mapLength c F := by
  let h : LinearMap.BilinForm ℝ V := innerₗ V
  have hb : OrthoFrame h b.toBasis := fun i j => orthonormal_iff_ite.mp b.orthonormal i j
  have hc : OrthoFrame h c.toBasis := fun i j => orthonormal_iff_ite.mp c.orthonormal i j
  exact congrArg Real.sqrt (norm_sum_invariant hb hc F)

theorem curvatureLength_invariant (hb : OrthoFrame g b) (hc : OrthoFrame g c)
    (e : OrthonormalBasis ν ℝ V) (R : T →ₗ[ℝ] T →ₗ[ℝ] V →ₗ[ℝ] V) :
    curvatureLength e (fun i j => R (b i) (b j)) =
      curvatureLength e (fun i j => R (c i) (c j)) := by
  unfold curvatureLength pairLength
  simp only [Real.norm_eq_abs, sq_abs, mapLength, length_sq]
  apply congrArg Real.sqrt
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  conv_rhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  let P : T →ₗ[ℝ] T →ₗ[ℝ] V := LinearMap.mk₂ ℝ (fun x y => R x y (e k))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  exact norm_double_sum_invariant hb hc P

/-- The two sums in the exact curvature term contract all occurrences of each
base index. They can be changed independently. -/
theorem curvature_contraction_invariant (hb : OrthoFrame g b) (hc : OrthoFrame g c)
    (J : T →ₗ[ℝ] V) (F : V →ₗ[ℝ] W)
    (R : T →ₗ[ℝ] T →ₗ[ℝ] V →ₗ[ℝ] V) (S : T →ₗ[ℝ] T →ₗ[ℝ] W →ₗ[ℝ] W) :
    (∑ i, ∑ j, ⟪F (J (b j)), S (b i) (b j) (F (J (b i))) - F (R (b i) (b j) (J (b i)))⟫) =
    ∑ i, ∑ j, ⟪F (J (c j)), S (c i) (c j) (F (J (c i))) - F (R (c i) (c j) (J (c i)))⟫ := by
  let A (x y : T) := ⟪F (J y), S x y (F (J x)) - F (R x y (J x))⟫
  calc
    _ = ∑ i, ∑ j, A (b i) (c j) := by
      apply Finset.sum_congr rfl
      intro i _
      let x := b i
      let C : LinearMap.BilinForm ℝ T := LinearMap.mk₂ ℝ
        (fun y z => ⟪F (J y), S x z (F (J x)) - F (R x z (J x))⟫)
        (by intros; simp [inner_add_left]) (by intros; simp [inner_smul_left])
        (by intros; simp [inner_add_right, inner_sub_right]; ring)
        (by intros; simp [inner_smul_right, inner_sub_right, mul_sub])
      exact sum_diagonal hb hc C
    _ = _ := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      let y := c j
      let C : LinearMap.BilinForm ℝ T := LinearMap.mk₂ ℝ
        (fun x z => ⟪F (J y), S x y (F (J z)) - F (R x y (J z))⟫)
        (by intros; simp [inner_add_right, inner_sub_right]; ring)
        (by intros; simp [inner_smul_right, inner_sub_right, mul_sub])
        (by intros; simp [inner_add_right, inner_sub_right]; ring)
        (by intros; simp [inner_smul_right, inner_sub_right, mul_sub])
      exact sum_diagonal hb hc C

theorem curvatureLength_change_source (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ V)
    (R : ν → ν → V →ₗ[ℝ] V) :
    curvatureLength b R = curvatureLength c R := by
  unfold curvatureLength
  simp_rw [mapLength_invariant b c]

/-- Pull the second input of the induced derivative back along the isometry. -/
def pulled (L : T →ₗ[ℝ] V →ₗ[ℝ] W) (J : T →ₗ[ℝ] V) : T →ₗ[ℝ] T →ₗ[ℝ] W :=
  LinearMap.mk₂ ℝ (fun x y => L x (J y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- The two assertions of the divergence estimate in the indicated bases. The
curvature lengths can be read in any pair of orthonormal fibre bases. -/
def Bound {μ : Type*} [Fintype μ] (b : Basis ι ℝ T) (e : OrthonormalBasis μ ℝ V)
    (d : OrthonormalBasis ν ℝ W) (m : ℕ) (J : T →ₗ[ℝ] V) (F : V →ₗ[ℝ] W)
    (L : T →ₗ[ℝ] V →ₗ[ℝ] W) (Q : T →ₗ[ℝ] T →ₗ[ℝ] V)
    (R : T →ₗ[ℝ] T →ₗ[ℝ] V →ₗ[ℝ] V) (S : T →ₗ[ℝ] T →ₗ[ℝ] W →ₗ[ℝ] W) (div : ℝ) : Prop :=
  let P := fun i j => pulled L J (b i) (b j)
  let A := fun i j => Q (b i) (b j)
  let H := curvatureLength e (fun i j => R (b i) (b j))
  let H' := curvatureLength d (fun i j => S (b i) (b j))
  let δ := div - principal P
  |δ| ≤ 4 * (m : ℝ) ^ 2 *
    ((H + H') * mapLength e F ^ 2 + pairLength A * mapLength e F * pairLength P) ∧
  (Q = 0 → δ =
    ∑ i, ∑ j, ⟪F (J (b j)), S (b i) (b j) (F (J (b i))) - F (R (b i) (b j) (J (b i)))⟫)

theorem Bound.change {μ μ' : Type*} [Fintype μ] [Fintype μ'] [DecidableEq μ] [DecidableEq μ']
    {e : OrthonormalBasis μ ℝ V} {d : OrthonormalBasis ν ℝ W} {m : ℕ}
    {J : T →ₗ[ℝ] V} {F : V →ₗ[ℝ] W} {L : T →ₗ[ℝ] V →ₗ[ℝ] W}
    {Q : T →ₗ[ℝ] T →ₗ[ℝ] V}
    {R : T →ₗ[ℝ] T →ₗ[ℝ] V →ₗ[ℝ] V} {S : T →ₗ[ℝ] T →ₗ[ℝ] W →ₗ[ℝ] W} {div : ℝ}
    (h : Bound b e d m J F L Q R S div) (hb : OrthoFrame g b) (hc : OrthoFrame g c)
    (e' : OrthonormalBasis μ' ℝ V) : Bound c e' d m J F L Q R S div := by
  unfold Bound at h ⊢
  dsimp only at h ⊢
  rw [pairLength_invariant hb hc, pairLength_invariant hb hc,
    principal_invariant hb hc, mapLength_invariant e e',
    curvatureLength_invariant hb hc, curvatureLength_invariant hb hc,
    curvatureLength_change_source e e', curvature_contraction_invariant hb hc] at h
  exact h

end Curvature.Current
