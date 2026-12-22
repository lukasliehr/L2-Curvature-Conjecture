import Curvature.Optical.CutRows.Splitting

/-!
# One null normal and three tangent slots

Codazzi row of `st:closure-frame:cut`. The uncontracted calculation
uses a single sign parameter for the two null normals. The contraction
differentiates the intrinsic trace, not just the two diagonal entries
in a frame fixed at the point.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutRows

open Chart CutAmbient CutLevel NormalFoliation
open Tensor (oneFormEquiv)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

attribute [local instance] CutLevel.finite

variable {C : CutLevel E M} {t v : ℝ} {Q : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s} (R : C.Realization t A Q L)

local notation "z₀" => atCut t A p
local notation "Z" => ℝ × E

private theorem normal_symm_at {N : Z → Z} (hN : ContDiffOn ℝ ∞ N Q.W)
    (hn : ∀ x ∈ Q.Y, ∀ u, Q.g (t,x) (N (t,x)) (C.vertical u) = 0)
    {r : E} (hz : (t,r) ∈ Q.W) (u w : Plane) :
    Q.second N (t,r) (C.vertical u) (C.vertical w) =
      Q.second N (t,r) (C.vertical w) (C.vertical u) := by
  have hp (x y : Plane) :
      Q.second N (t,r) (C.vertical x) (C.vertical y) +
        Q.g (t,r) (christoffel Q.g (t,r) (C.vertical x) (C.vertical y)) (N (t,r)) = 0 := by
    have H := Q.constant_pair_derivative hz hN (contDiffOn_const (c := C.vertical y))
      (fun z hz => hn z hz y) (C.split.symm (0,x))
    rw [D_const] at H
    exact H
  have he := hp w u
  rw [Q.block.ambient.christoffel_symm hz] at he
  exact add_right_cancel ((hp u w).trans he.symm)

theorem one_normal {N : Z → Z} {k : C.CovField v 1} {H : C.CovField v 2} (σ : ℝ)
    (hN : ContDiffOn ℝ ∞ N Q.W)
    (hn : ∀ x ∈ Q.Y, ∀ u, Q.g (t,x) (N (t,x)) (C.vertical u) = 0)
    (he : C.TensorExtends t A p H (two (Q.second N)))
    (hp : ∀ x y w : C.tangent p,
      Q.g z₀ (D Q.g N z₀ (R.push y)) (christoffel Q.g z₀ (R.push x) (R.push w)) =
        bilinear (H p) y (conn R x w) - σ * oneFormEquiv _ (k p) y * bilinear (H p) x w)
    (x y w : C.tangent p) :
    curvatureValue Q.g z₀ (R.push x) (R.push y) (R.push w) (N z₀) =
      bilinear (C.covariant H p x) w y - bilinear (C.covariant H p y) x w +
        σ * (oneFormEquiv _ (k p) y * bilinear (H p) x w -
          oneFormEquiv _ (k p) x * bilinear (H p) y w) := by
  letI := FiniteDimensional.complete ℝ E
  have hs (u r : C.tangent p) : bilinear (H p) u r = bilinear (H p) r u := by
    rw [two_value R he,two_value R he,normal_symm R hN hn]
  have hd (u r : C.tangent p) :
      DifferentiableAt ℝ (fun z => Q.second N z (R.push u) (R.push r)) z₀ :=
    ((((Q.second_smooth hN).clm_apply contDiffOn_const).clm_apply contDiffOn_const).contDiffAt
      (Q.isOpen.mem_nhds (mem_box R))).differentiableAt (by simp)
  have he' := derivative_eq R (hd y w) (hd w y)
    (fun z hz => by
      rw [← show C.vertical (R.frame y) = R.push y from R.vertical_eq y,
        ← show C.vertical (R.frame w) = R.push w from R.vertical_eq w]
      exact normal_symm_at hN hn hz _ _) x
  have h := pair_commutator Q.block.ambient (mem_box R) (R.push x) (R.push y)
    hN (contDiffOn_const (c := R.push w))
  rw [D_const,D_const,hp,hp] at h
  have h₁ := derivative_two R (Q.second_smooth hN) he x w y
  have h₂ := derivative_two R (Q.second_smooth hN) he y x w
  rw [conn_symm R y x] at h₂
  rw [hs (conn R x w) y,hs w (conn R x y)] at h₁
  refine h.trans ?_
  erw [he',h₁,h₂]
  ring

theorem contraction {N : Z → Z} {k : C.CovField v 1} {H : C.CovField v 2} (σ : ℝ)
    (hN : ContDiffOn ℝ ∞ N Q.W)
    (hn : ∀ x ∈ Q.Y, ∀ u, Q.g (t,x) (N (t,x)) (C.vertical u) = 0)
    (he : C.TensorExtends t A p H (two (Q.second N)))
    (hp : ∀ x y w : C.tangent p,
      Q.g z₀ (D Q.g N z₀ (R.push y)) (christoffel Q.g z₀ (R.push x) (R.push w)) =
        bilinear (H p) y (conn R x w) - σ * oneFormEquiv _ (k p) y * bilinear (H p) x w)
    {e : Basis (Fin 2) ℝ (C.tangent p)} (hb : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (y : C.tangent p) :
    ∑ i, curvatureValue Q.g z₀ (R.push (e i)) (R.push y) (R.push (e i)) (N z₀) =
      C.div H p e y - C.dP (C.trace H) p y +
        σ * (C.trace H p * oneFormEquiv _ (k p) y - C.dot H k p y) := by
  obtain ⟨W,hw,hm,_,hH⟩ := R.regular_local Q.isOpen (mem_box R)
    (two_smooth (Q.second_smooth hN)) he
  simp_rw [one_normal R σ hN hn he hp]
  rw [C.dP_trace hb hw hm hH,C.trace_eq hb,C.dot_eq hb,div]
  simp only [Fin.sum_univ_two]
  ring

namespace Model

variable [FiniteDimensional ℝ V] {R} {F : Tensor V 0 4} {f : Fields C v}
    (m : Model R F f)
include m

private theorem pair_L (x y w : C.tangent p) :
    Q.g z₀ (D Q.g Q.L z₀ (R.push y)) (christoffel Q.g z₀ (R.push x) (R.push w)) =
      bilinear (f.χ p) y (conn R x w) - (-1) * oneFormEquiv _ (f.κ p) y *
        bilinear (f.χ p) x w := by
  obtain ⟨h₁,_,h₂,_⟩ := m.normal_deriv y
  rw [Q.block.ambient.symm _ (mem_box R),m.pair_split,m.normal_L,m.normal_B,h₁,h₂,
    ← R.fixed_cov,Q.block.ambient.symm _ (mem_box R) (R.push _),two_value R m.outgoing y,
    Box.second_apply,conn]
  ring

private theorem pair_B (x y w : C.tangent p) :
    Q.g z₀ (D Q.g Q.B z₀ (R.push y)) (christoffel Q.g z₀ (R.push x) (R.push w)) =
      bilinear (f.χBar p) y (conn R x w) - 1 * oneFormEquiv _ (f.κ p) y *
        bilinear (f.χBar p) x w := by
  obtain ⟨_,h₁,_,h₂⟩ := m.normal_deriv y
  rw [Q.block.ambient.symm _ (mem_box R),m.pair_split,m.normal_L,m.normal_B,h₁,h₂,
    ← R.fixed_cov,Q.block.ambient.symm _ (mem_box R) (R.push _),two_value R m.incoming y,
    Box.second_apply,conn]
  ring

theorem codazzi {e : Basis (Fin 2) ℝ (C.tangent p)}
    (hb : Observer.OrthoFrame (C.γ v p).toBilinForm e) (y : C.tangent p) :
    (∑ i, Bel.value F (L.e (e i)).val (L.e y).val (L.e (e i)).val (s.T + s.N) =
      C.div f.χ p e y - C.dP (C.trace f.χ) p y -
        (C.trace f.χ p * oneFormEquiv _ (f.κ p) y - C.dot f.χ f.κ p y)) ∧
    (∑ i, Bel.value F (L.e (e i)).val (L.e y).val (L.e (e i)).val (s.T - s.N) =
      C.div f.χBar p e y - C.dP (C.trace f.χBar) p y +
        (C.trace f.χBar p * oneFormEquiv _ (f.κ p) y - C.dot f.χBar f.κ p y)) := by
  constructor
  · have h := contraction R (-1) Q.L_smooth
      (fun _ hx u => (perpendicular R.patch hx u).1) m.outgoing m.pair_L hb y
    rw [neg_one_mul,← sub_eq_add_neg] at h
    simp only [m.curvature,m.outgoing_eq]
    exact h
  · have h := contraction R 1 Q.B_smooth
      (fun _ hx u => (perpendicular R.patch hx u).2) m.incoming m.pair_B hb y
    rw [one_mul] at h
    simp only [m.curvature,m.incoming_eq]
    exact h

end Model
end Curvature.Optical.CutRows
