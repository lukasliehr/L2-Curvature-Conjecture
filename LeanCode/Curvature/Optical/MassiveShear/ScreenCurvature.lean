import Curvature.Optical.AngularGeometry.NullFrame
import Curvature.Optical.AngularGeometry.ShearBound
import Curvature.Optical.MassiveShear.Fields
import Curvature.Optical.ScreenAlgebra

/-!
# The screen curvature along the null directions

For `st:a19-massive-shear:commutators`. In a vacuum the curvature entries with one null and three
screen vectors are products of the metric with `β` and `β̲`. The rows in a frame extend to all
screen vectors by linearity, and `2N = L - B` gives the row of the spatial normal.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

include hp hθ

private theorem four_at (X Y Z U : ℝ × E) :
    D.four p X Y Z U = (P.optical p θ).four (P.point p θ).1 X Y Z U := by
  rw [four,metric_at (P := P) hp hθ]
  rfl

include P in
theorem pair_first (X Y Z U : ℝ × E) : D.four p X Y Z U = D.four p Z U X Y := by
  rw [four_at (P := P) hp hθ,four_at (P := P) hp hθ,
    LocalMetric.four_pair (P := (P.optical p θ).toLocalMetric) (mem_point hp hθ).1]

include P in
theorem swap_last (X Y Z U : ℝ × E) : D.four p X Y Z U = -D.four p X Y U Z := by
  rw [four_at (P := P) hp hθ,four_at (P := P) hp hθ,
    LocalMetric.four_swap_last (P := (P.optical p θ).toLocalMetric) (mem_point hp hθ).1]

/-- Two covectors which agree on an orthonormal pair agree on the screen. -/
theorem pair_ext {e : Index → ℝ × E} (h : P.ScreenPair p θ e) {U W : (ℝ × E) →L[ℝ] ℝ}
    (he : ∀ c, U (e c) = W (e c)) {X : ℝ × E} (hX : P.proj p θ X = X) : U X = W X := by
  rw [h.expand hp hθ hX]
  simp only [map_sum,map_smul,he]

variable {a X Y : ℝ × E} (ha : P.proj p θ a = a) (hX : P.proj p θ X = X)
    (hY : P.proj p θ Y = Y)

/-- A trilinear identity on the screen follows from its entries in one orthonormal pair. -/
private theorem extend {e : Index → ℝ × E} (h : P.ScreenPair p θ e) (S : ℝ × E)
    (β : (ℝ × E) →L[ℝ] ℝ) (he : ∀ i c j, D.four p S (e i) (e c) (e j) =
      D.metric p (e c) (e i) * β (e j) - D.metric p (e i) (e j) * β (e c))
    (ha : P.proj p θ a = a) (hX : P.proj p θ X = X) (hY : P.proj p θ Y = Y) :
    D.four p S a X Y = D.metric p X a * β Y - D.metric p a Y * β X := by
  have h₁ (i c : Index) {Y : ℝ × E} (hY : P.proj p θ Y = Y) : D.four p S (e i) (e c) Y =
      D.metric p (e c) (e i) * β Y - D.metric p (e i) Y * β (e c) := by
    refine pair_ext hp hθ h (U := ((D.metric p).flip (e c)).comp (D.Rop p S (e i)))
      (W := D.metric p (e c) (e i) • β - β (e c) • D.metric p (e i)) (fun j => ?_) hY |>.trans ?_
    · refine (he i c j).trans ?_
      change _ = D.metric p (e c) (e i) * β (e j) - β (e c) * D.metric p (e i) (e j)
      ring
    · change D.metric p (e c) (e i) * β Y - β (e c) * D.metric p (e i) Y = _
      ring
  have h₂ (i : Index) {X Y : ℝ × E} (hX : P.proj p θ X = X) (hY : P.proj p θ Y = Y) :
      D.four p S (e i) X Y = D.metric p X (e i) * β Y - D.metric p (e i) Y * β X := by
    refine pair_ext hp hθ h (U := D.metric p (D.Rop p S (e i) Y))
      (W := β Y • (D.metric p).flip (e i) - D.metric p (e i) Y • β) (fun c => ?_) hX |>.trans ?_
    · refine (h₁ i c hY).trans ?_
      change _ = β Y * D.metric p (e c) (e i) - D.metric p (e i) Y * β (e c)
      ring
    · change β Y * D.metric p X (e i) - D.metric p (e i) Y * β X = _
      ring
  refine pair_ext hp hθ h (U := ((D.metric p).flip X).comp ((D.Rop p S).flip Y))
    (W := β Y • D.metric p X - β X • (D.metric p).flip Y) (fun i => ?_) ha |>.trans ?_
  · refine (h₂ i hX hY).trans ?_
    change _ = β Y * D.metric p X (e i) - β X * D.metric p (e i) Y
    ring
  · change β Y * D.metric p X a - β X * D.metric p a Y = _
    ring

private theorem rows (hv : D.Vacuum) : ∃ e, P.ScreenPair p θ e ∧
    (∀ i c j, D.four p (P.L p θ) (e i) (e c) (e j) =
      D.metric p (e c) (e i) * P.beta p θ (e j) - D.metric p (e i) (e j) * P.beta p θ (e c)) ∧
    ∀ i c j, D.four p (P.B p θ) (e i) (e c) (e j) =
      D.metric p (e c) (e i) * (-betaBar P p θ) (e j) -
        D.metric p (e i) (e j) * (-betaBar P p θ) (e c) := by
  let o : Orientation ℝ (ℝ × E) Slot := (PhaseSlab.observerBasis D p).orientation
  obtain ⟨b,h⟩ := P.exists_frame hp hθ o
  have hs := h.screenPair hp hθ
  have hI := ScreenAlgebra.identities (h.weyl hp hθ hv) (h.lorentz hp hθ) (h.oriented hp hθ)
  have hL : Bel.Null.outgoing b = P.L p θ := by
    rw [Bel.Null.outgoing,h.time,h.normal]
    rfl
  have hB : Bel.Null.incoming b = P.B p θ := by
    rw [Bel.Null.incoming,h.time,h.normal]
    rfl
  have hsymm (X Y : ℝ × E) : D.metric p X Y = D.metric p Y X := (P.laws hp hθ).symm X Y
  have hδ (a c : Index) : ScreenAlgebra.delta a c = D.metric p (axis b a) (axis b c) :=
    (hs.pair a c).symm
  refine ⟨axis b,hs,fun i c j => ?_,fun i c j => ?_⟩
  · have hh := hI.beta c j i
    rw [value_curv,hL,← h.beta hp hθ,← h.beta hp hθ,hδ,hδ] at hh
    rw [pair_first (P := P) hp hθ,swap_last (P := P) hp hθ,hh,hsymm (axis b i) (axis b j)]
    ring
  · have hbar (a : Index) : Bel.Null.betaBar b (D.curv p) a = betaBar P p θ (axis b a) := by
      rw [betaBar_apply,hs.fix hp hθ,Bel.Null.betaBar,value_curv,hL,hB]
    have hh := hI.betaBar c j i
    rw [value_curv,hB,hbar,hbar,hδ,hδ] at hh
    rw [pair_first (P := P) hp hθ,hh,hsymm (axis b i) (axis b j)]
    change _ = D.metric p (axis b c) (axis b i) * -betaBar P p θ (axis b j) -
      D.metric p (axis b j) (axis b i) * -betaBar P p θ (axis b c)
    ring

include ha hX hY

/-- `R(L,a,X,Y) = g(X,a)β(Y) - g(a,Y)β(X)` on the screen. -/
theorem curvature_L (hv : D.Vacuum) : D.four p (P.L p θ) a X Y =
    D.metric p X a * P.beta p θ Y - D.metric p a Y * P.beta p θ X := by
  obtain ⟨e,he,h,-⟩ := rows (P := P) hp hθ hv
  exact extend hp hθ he _ _ h ha hX hY

/-- `R(B,a,X,Y) = -g(X,a)β̲(Y) + g(a,Y)β̲(X)` on the screen. -/
theorem curvature_B (hv : D.Vacuum) : D.four p (P.B p θ) a X Y =
    -(D.metric p X a * betaBar P p θ Y) + D.metric p a Y * betaBar P p θ X := by
  obtain ⟨e,he,-,h⟩ := rows (P := P) hp hθ hv
  refine (extend hp hθ he _ _ h ha hX hY).trans ?_
  change D.metric p X a * -betaBar P p θ Y - D.metric p a Y * -betaBar P p θ X = _
  ring

/-- The row of the spatial normal, with `½(β+β̲)`. -/
theorem curvature_N (hv : D.Vacuum) : D.four p (P.N p θ) a X Y =
    (1/2) * (D.metric p X a * (P.beta p θ Y + betaBar P p θ Y) -
      D.metric p a Y * (P.beta p θ X + betaBar P p θ X)) := by
  have hN : P.N p θ = (1/2 : ℝ) • (P.L p θ - P.B p θ) := by
    change P.N p θ = (1/2 : ℝ) • (D.T p + P.N p θ - (D.T p - P.N p θ))
    module
  have hs : D.four p (P.N p θ) a X Y =
      (1/2) * (D.four p (P.L p θ) a X Y - D.four p (P.B p θ) a X Y) := by
    rw [hN]
    simp only [four,map_smul,map_sub,smul_apply,sub_apply,smul_eq_mul]
  rw [hs,curvature_L hp hθ ha hX hY hv,curvature_B hp hθ ha hX hY hv]
  ring

end Curvature.Optical.MassiveShear
