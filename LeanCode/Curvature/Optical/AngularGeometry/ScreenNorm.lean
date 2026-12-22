import Curvature.Optical.AngularGeometry.CurvatureFields
import Curvature.Optical.AngularGeometry.Cuts
import Curvature.Optical.AngularGeometry.FrameBounds

/-!
# The induced norm of screen tensors

The norms of `st:fm114-1:geometry` on covariant screen tensors of any rank. The norm is the square
sum of the components in an orthonormal pair of the screen plane. It does not depend on the pair,
since `∑ U(e_a)² = U(Π U♯)` for a covector and the general case follows slot by slot.
-/

open Finset Module Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Families with the same square sums of covectors have the same square sums of tensors. -/
theorem frameLength_congr {e : ι → V} {f : κ → V}
    (h : ∀ U : V →L[ℝ] ℝ, ∑ a, U (e a) ^ 2 = ∑ a, U (f a) ^ 2) :
    ∀ {r : ℕ} (F : V [×r]→L[ℝ] ℝ), frameLength e F = frameLength f F := by
  have key : ∀ (r : ℕ) (F : V [×r]→L[ℝ] ℝ), frameLength e F ^ 2 = frameLength f F ^ 2 := by
    intro r
    induction r with
    | zero =>
      intro F
      rw [frameLength_sq,frameLength_sq,Fintype.sum_unique,Fintype.sum_unique]
      exact congrArg (F · ^ 2) (Subsingleton.elim _ _)
    | succ r ih =>
      intro F
      have hc (g : V) : ∑ x : Fin r → ι, F ((0 : Fin (r+1)).insertNth g (e ∘ x) :
          Fin (r+1) → V) ^ 2 = ∑ x : Fin r → κ, F ((0 : Fin (r+1)).insertNth g (f ∘ x) :
          Fin (r+1) → V) ^ 2 := by
        have := ih (curry V 0 F g)
        rwa [frameLength_sq,frameLength_sq] at this
      have hl (x : Fin r → κ) : ∑ c, F ((0 : Fin (r+1)).insertNth (e c) (f ∘ x) :
          Fin (r+1) → V) ^ 2 = ∑ c, F ((0 : Fin (r+1)).insertNth (f c) (f ∘ x) :
          Fin (r+1) → V) ^ 2 := by
        let U : V →L[ℝ] ℝ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => V) ℝ
          (f ∘ x)).comp (curry V 0 F)
        exact h U
      rw [frameLength_slot e 0,frameLength_slot f 0,sum_comm,sum_congr rfl fun c _ => hc (e c),
        sum_comm]
      exact sum_congr rfl fun x _ => hl x
  intro r F
  exact (pow_left_inj₀ (frameLength_nonneg e F) (frameLength_nonneg f F) two_ne_zero).mp (key r F)

/-- The length of a covector. -/
theorem frameLength_one (e : κ → V) (a : V →L[ℝ] ℝ) :
    frameLength e (one a) = √(∑ c, a (e c) ^ 2) := by
  rw [frameLength_eq]
  exact congrArg _ ((Equiv.funUnique (Fin 1) κ).sum_comp fun c => a (e c) ^ 2)

/-- The length of a bilinear form. -/
theorem frameLength_two (e : κ → V) (S : Form V) :
    frameLength e (two S) = √(∑ a, ∑ c, S (e a) (e c) ^ 2) := by
  rw [frameLength_eq,← Fintype.sum_prod_type']
  exact congrArg _ ((finTwoArrowEquiv κ).sum_comp fun x => S (e x.1) (e x.2) ^ 2)

namespace PositivePhase

open Bel.Null (Index axis)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A} {r : ℕ}

/-- An orthonormal pair in the screen plane. -/
structure ScreenPair (p : ℝ × M) (θ : A) (e : Index → ℝ × E) : Prop where
  mem : ∀ a, e a ∈ P.plane p θ
  pair : ∀ a c, D.metric p (e a) (e c) = if a = c then 1 else 0

open Classical in
/-- An arbitrary orthonormal pair of the screen plane. -/
def somePair (p : ℝ × M) (θ : A) : Index → ℝ × E :=
  if h : ∃ e, P.ScreenPair p θ e then h.choose else 0

/-- The induced norm of a covariant screen tensor. -/
def size (p : ℝ × M) (θ : A) (F : (ℝ × E) [×r]→L[ℝ] ℝ) : ℝ := frameLength (P.somePair p θ) F

/-- The section derivative `∇̸F` with the derivative in the first slot. -/
def nabla (θ : A) (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M) : (ℝ × E) [×(r+1)]→L[ℝ] ℝ :=
  ((pullL (P.proj p θ)).comp ((D.covT p fun p' => pull (P.proj p' θ) (F p')).comp
    (P.proj p θ))).uncurryLeft

theorem nabla_apply (θ : A) (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M)
    (m : Fin (r+1) → ℝ × E) :
    P.nabla θ F p m = P.DP θ F p (P.proj p θ (m 0)) (Fin.tail m) := rfl

theorem size_nonneg (F : (ℝ × E) [×r]→L[ℝ] ℝ) : 0 ≤ P.size p θ F := frameLength_nonneg _ F

theorem size_add {r : ℕ} (F H : (ℝ × E) [×r]→L[ℝ] ℝ) :
    P.size p θ (F + H) ≤ P.size p θ F + P.size p θ H := frameLength_add F H
theorem size_sub {r : ℕ} (F H : (ℝ × E) [×r]→L[ℝ] ℝ) :
    P.size p θ (F - H) ≤ P.size p θ F + P.size p θ H := frameLength_sub _ F H
theorem size_neg {r : ℕ} (F : (ℝ × E) [×r]→L[ℝ] ℝ) : P.size p θ (-F) = P.size p θ F :=
  frameLength_neg F
theorem size_smul {r : ℕ} (c : ℝ) (F : (ℝ × E) [×r]→L[ℝ] ℝ) :
    P.size p θ (c • F) = |c| * P.size p θ F := frameLength_smul c F

variable {P} [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]

section Points

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- The screen projection is symmetric. -/
theorem proj_pair (X Z : ℝ × E) :
    D.metric p (P.proj p θ X) Z = D.metric p X (P.proj p θ Z) := by
  have hL := P.laws hp hθ
  have h₁ : D.metric p (P.proj p θ X) Z = D.metric p X Z + D.metric p X (D.T p) *
      D.metric p (D.T p) Z - D.metric p X (P.N p θ) * D.metric p (P.N p θ) Z := by
    change D.metric p (X + D.metric p X (D.T p) • D.T p - D.metric p X (P.N p θ) • P.N p θ) Z = _
    simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
  have h₂ : D.metric p X (P.proj p θ Z) = D.metric p X Z + D.metric p Z (D.T p) *
      D.metric p X (D.T p) - D.metric p Z (P.N p θ) * D.metric p X (P.N p θ) := by
    change D.metric p X (Z + D.metric p Z (D.T p) • D.T p - D.metric p Z (P.N p θ) • P.N p θ) = _
    simp only [map_add,map_sub,map_smul,smul_eq_mul]
  rw [h₁,h₂,show D.metric p (D.T p) Z = D.metric p Z (D.T p) from hL.symm _ _,
    show D.metric p (P.N p θ) Z = D.metric p Z (P.N p θ) from hL.symm _ _]
  ring

namespace ScreenPair

variable {e f : Index → ℝ × E} (h : P.ScreenPair p θ e)
include h

theorem fix (a : Index) : P.proj p θ (e a) = e a := (P.plane_proj hp hθ).mp (h.mem a)

/-- The screen projection in an orthonormal pair. -/
theorem proj (X : ℝ × E) : P.proj p θ X = ∑ a, D.metric p X (e a) • e a := by
  have hs (c : Index → ℝ) (d : Index) : D.metric p (∑ a, c a • e a) (e d) = c d := by
    simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,h.pair,smul_eq_mul]
    simp
  let w : Index → P.plane p θ := fun a => ⟨e a,h.mem a⟩
  have hw : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.mpr fun c hc d => ?_
    have h₀ : ∑ a, c a • e a = 0 := by simpa [w] using congrArg Subtype.val hc
    rw [← hs c d,h₀,map_zero,zero_apply]
  have hd : Fintype.card Index = finrank ℝ (P.plane p θ) := by
    rw [P.plane_rank hp hθ,Fintype.card_fin]
  let B := basisOfLinearIndependentOfCardEqFinrank hw hd
  have hm : P.proj p θ X ∈ P.plane p θ := (P.plane_proj hp hθ).mpr ((P.laws hp hθ).proj_proj X)
  have hX : P.proj p θ X = ∑ a, B.repr ⟨_,hm⟩ a • e a := by
    have := congrArg Subtype.val (B.sum_repr ⟨_,hm⟩)
    simpa [B,w] using this.symm
  rw [hX]
  refine sum_congr rfl fun a _ => congrArg (· • e a) ?_
  rw [← hs (fun a => B.repr ⟨_,hm⟩ a) a,← hX,proj_pair hp hθ,h.fix hp hθ]

/-- `∑ U(e_a)² = U(Π U♯)`. -/
theorem square (U : (ℝ × E) →L[ℝ] ℝ) :
    ∑ a, U (e a) ^ 2 = U (P.proj p θ (D.sharp p U)) := by
  have hU (X : ℝ × E) : D.metric p (D.sharp p U) X = U X := (P.laws hp hθ).sharp_pair U X
  simp only [h.proj hp hθ,map_sum,map_smul,hU,smul_eq_mul,pow_two]

/-- The square sum of the components is the same in all orthonormal pairs. -/
theorem size (F : (ℝ × E) [×r]→L[ℝ] ℝ) : P.size p θ F = frameLength e F := by
  have hs : P.ScreenPair p θ (P.somePair p θ) := by
    have he : ∃ e, P.ScreenPair p θ e := ⟨e,h⟩
    rw [somePair,dif_pos he]
    exact he.choose_spec
  exact frameLength_congr (fun U => by rw [hs.square hp hθ,h.square hp hθ]) F

theorem size_one (a : (ℝ × E) →L[ℝ] ℝ) : P.size p θ (one a) = √(∑ c, a (e c) ^ 2) := by
  rw [h.size hp hθ,frameLength_one]

theorem size_two (S : Form (ℝ × E)) :
    P.size p θ (two S) = √(∑ a, ∑ c, S (e a) (e c) ^ 2) := by
  rw [h.size hp hθ,frameLength_two]

end ScreenPair

/-- The screen vectors of a frame form an orthonormal pair of the screen plane. -/
theorem Frame.screenPair {o : Orientation ℝ (ℝ × E) Slot} {b : Basis Slot ℝ (ℝ × E)}
    (h : P.Frame o p θ b) : P.ScreenPair p θ (axis b) where
  mem a := by
    rw [P.plane_proj hp hθ]
    refine Jet.Laws.proj_eq (j := P.jet p θ) ?_ ?_
    · refine Eq.trans (congrArg (D.metric p (axis b a)) h.time.symm)
        ((h.pair _ _).trans (if_neg ?_))
      fin_cases a <;> decide
    · refine Eq.trans (congrArg (D.metric p (axis b a)) h.normal.symm)
        ((h.pair _ _).trans (if_neg ?_))
      fin_cases a <;> decide
  pair a c := by
    refine (h.pair _ _).trans ?_
    fin_cases a <;> fin_cases c <;> simp

/-- The norm of a screen vector is the norm of its covector. -/
theorem size_flat {X : ℝ × E} (hX : X ∈ P.plane p θ) {e : Index → ℝ × E}
    (h : P.ScreenPair p θ e) : P.size p θ (one (D.metric p X)) = √(D.metric p X X) := by
  rw [h.size_one hp hθ,h.square hp hθ]
  have hs : D.sharp p (D.metric p X) = X :=
    (P.laws hp hθ).ext fun Z => (P.laws hp hθ).sharp_pair _ Z
  rw [hs,(P.plane_proj hp hθ).mp hX]

end Points

end PositivePhase

end Curvature.Optical.AngularGeometry
