import Curvature.Coulomb.Setting.Values
import Curvature.Coulomb.Window.Evaluation

/-!
# Linear matrix equations in the coordinate spaces

The analytic part of `st:fd042-1:fermi-frame`. For a coefficient C which is a smooth path in every
`Hʳ` the equation `Ṁ = CM` with bounded initial matrix `M₀ ∈ C_b^r` is solved for `M - M₀` in
`Hʳ⁺²` by the Volterra equivalence. The continuous representatives satisfy the equation at every
point, so uniqueness at a point shows that the solutions of all orders agree.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Coulomb.Window

open Weighted (JetIndex X degree)
open Connection
open Connection.Buffer (Cb H path_iff path_singleton)
open Sobolev (axis classicalGradient Gradient)

/-- The matrix product as a bounded bilinear map. -/
def product := bilinear (LinearMap.mul ℝ Mat₃)

@[simp] theorem product_apply (A B : Mat₃) : product A B = A * B := rfl

private theorem operator_smooth {F G Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : F →L[ℝ] G →L[ℝ] Y) {y : ℝ → F} {s : Set ℝ} (hy : ContDiffOn ℝ ∞ y s) :
    ContDiffOn ℝ ∞ (fun t => T (y t)) s := T.contDiff.comp_contDiffOn hy

variable {a b : ℝ} {C : ℝ → X → Mat₃} {M₀ : X → Mat₃}

/-- Pointwise uniqueness for `Ṁ = CM`. -/
theorem matrix_unique (hab : a < b) {A : ℝ → Mat₃} (hA : ContinuousOn A (Icc a b)) {G : ℝ → Mat₃}
    (hG : ContinuousOn G (Icc a b)) {M N : ℝ → Mat₃} (h₀ : M a = N a)
    (hM : ∀ t ∈ Icc a b, HasDerivWithinAt M (A t * M t + G t) (Icc a b) t)
    (hN : ∀ t ∈ Icc a b, HasDerivWithinAt N (A t * N t + G t) (Icc a b) t) :
    EqOn M N (Icc a b) :=
  linear_unique (L := fun t => product (A t)) hab (product.continuous.comp_continuousOn hA) hG
    h₀ hM hN

/-- The members of a path at a fixed point. -/
theorem BoundedPath.at_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}
    (hab : a < b) {f : ℝ → X → V} (h : BoundedPath a b ⊤ r f) (x : X) :
    ContDiffOn ℝ ∞ (fun t => f t x) (Icc a b) := by
  obtain ⟨F,hF,he⟩ := h
  rw [Buffer.Path,if_neg hab.ne] at hF
  exact ((evaluation (V := V) r x).contDiff.comp_contDiffOn hF).congr
    fun t ht => (congrFun (he t ht) x).symm

/-- The continuous representative of the right side. -/
private theorem representative {r : ℕ} {G u₀ : Cb (r+2) Mat₃} {K w : H (r+2) Mat₃} {c : X → Mat₃}
    (hc : Continuous c) (hG : Cb.field G = c) (hK : H.value (r+2) K =ᵐ[volume] c) (x : X) :
    Cb.field (H.embedding r (H.multiply (r+2) product G w + H.multiply (r+2) product.flip u₀ K)) x =
      c x * Cb.field (H.embedding r w) x + c x * Cb.field u₀ x := by
  have h₁ := embedding_multiply product G w (embedding_continuous w) (H.embedding_ae w).symm x
  have h₂ := embedding_multiply product.flip u₀ K hc hK x
  have h₃ : product (Cb.field G x) (Cb.field (H.embedding r w) x) =
      c x * Cb.field (H.embedding r w) x := congrArg (· * _) (congrFun hG x)
  exact (embedding_add _ _ x).trans (congrArg₂ (· + ·) (h₁.trans h₃) h₂)

/-- The equation for `M - M₀` in one Sobolev space. Its representatives solve the equation at
every point. -/
theorem matrix_order (hab : a < b) (hC : ∀ r, SobolevPath a b ⊤ r C)
    (hc : ∀ t ∈ Icc a b, Continuous (C t)) (h₀ : ∀ r, ∃ u : Cb r Mat₃, Cb.field u = M₀) (r : ℕ) :
    ∃ N : ℝ → X → Mat₃, SobolevPath a b ⊤ (r+2) N ∧ (∀ x, N a x = 0) ∧
      (∀ t, Continuous (N t)) ∧ ∀ t ∈ Icc a b, ∀ x,
        HasDerivWithinAt (fun u => N u x) (C t x * N t x + C t x * M₀ x) (Icc a b) t := by
  obtain ⟨G,hG,heG⟩ := (hC (r+2+2)).bounded hc
  obtain ⟨K,hK,heK⟩ := hC (r+2)
  obtain ⟨u₀,hu₀⟩ := h₀ (r+2)
  rw [Buffer.Path,if_neg hab.ne] at hG hK
  let L (t : ℝ) : H (r+2) Mat₃ →L[ℝ] H (r+2) Mat₃ := H.multiply (r+2) product (G t)
  let f (t : ℝ) : H (r+2) Mat₃ := H.multiply (r+2) product.flip u₀ (K t)
  have hL : ContDiffOn ℝ ∞ L (Icc a b) := operator_smooth (H.multiply (r+2) product) hG
  have hf : ContDiffOn ℝ ∞ f (Icc a b) :=
    (H.multiply (r+2) product.flip u₀).contDiff.comp_contDiffOn hK
  obtain ⟨w,hw₀,hw,hd⟩ := linear_exists hab hL hf 0
  let N (t : ℝ) : X → Mat₃ := Cb.field (H.embedding r (w t))
  have hN (t : ℝ) : Continuous (N t) := (Cb.regular _).continuous
  refine ⟨N,⟨w,by rwa [Buffer.Path,if_neg hab.ne],fun t _ => (H.embedding_ae _).symm⟩,
    fun x => ?_,hN,fun t ht x => ?_⟩
  · change Cb.field (H.embedding r (w a)) x = 0
    rw [hw₀,map_zero]
    rfl
  · have h := ((evaluation (V := Mat₃) r x).comp (H.embedding r)).hasFDerivAt.comp_hasDerivWithinAt
      t (hd t ht)
    refine h.congr_deriv ((representative (hc t ht) (heG t ht) (heK t ht) x).trans ?_)
    rw [hu₀]

/-- The solution of `Ṁ = CM` with initial matrix `M₀`. -/
theorem matrix_solution (hab : a < b) (hC : ∀ r, SobolevPath a b ⊤ r C)
    (hc : ∀ t ∈ Icc a b, Continuous (C t)) (h₀ : ∀ r, ∃ u : Cb r Mat₃, Cb.field u = M₀) :
    ∃ M : ℝ → X → Mat₃, M a = M₀ ∧ (∀ r, SobolevPath a b ⊤ r fun t x => M t x - M₀ x) ∧
      (∀ r, BoundedPath a b ⊤ r M) ∧ ∀ t ∈ Icc a b, ∀ x,
        HasDerivWithinAt (fun u => M u x) (C t x * M t x) (Icc a b) t := by
  choose N hN h₁ h₂ h₃ using matrix_order hab hC hc h₀
  have hCx (x : X) : ContinuousOn (fun t => C t x) (Icc a b) :=
    (((hC (0+2)).bounded hc).at_point hab x).continuousOn
  have he (r : ℕ) (t) (ht : t ∈ Icc a b) : N r t = N 0 t := funext fun x =>
    matrix_unique (A := fun t => C t x) (G := fun t => C t x * M₀ x) hab (hCx x)
      ((hCx x).mul continuousOn_const)
      ((h₁ r x).trans (h₁ 0 x).symm) (fun t ht => h₃ r t ht x) (fun t ht => h₃ 0 t ht x) ht
  have hs (r : ℕ) : SobolevPath a b ⊤ (r+2) (N 0) :=
    (hN r).congr fun t ht => (he r t ht).symm
  refine ⟨fun t x => N 0 t x + M₀ x,funext fun x => ?_,fun r => ?_,fun r => ?_,fun t ht x => ?_⟩
  · change N 0 a x + M₀ x = M₀ x
    rw [h₁,zero_add]
  · refine ((hs r).mono (Nat.le_add_right r 2)).congr fun t _ => funext fun x => ?_
    exact add_sub_cancel_right _ _
  · exact ((hs r).bounded fun t _ => h₂ 0 t).add (boundedPath_const (h₀ r) a b)
  · refine ((h₃ 0 t ht x).add_const (M₀ x)).congr_deriv ?_
    exact (mul_add _ _ _).symm

end Curvature.Coulomb.Window
