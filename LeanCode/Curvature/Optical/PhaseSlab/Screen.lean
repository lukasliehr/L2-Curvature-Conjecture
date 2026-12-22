import Curvature.LinearAlgebra.Diagonal
import Curvature.Optical.AngularGeometry.Derived
import Curvature.Optical.PhaseSlab.Basic

/-!
# The screen of a section and its coefficients

For `st:fm136-1:optical-slab`. The metric is positive on the screen, which has orthonormal frames.
In any of them τ is the trace of χ. The raised forms `χZ = χ(ΠZ,·)^♯` and
`ζ = (k(N,·)|_P + d_P log b)^♯` are the screen vectors dual for the screen metric.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A}

/-- The trace `τ = tr_γ χ`. -/
def tau (p : ℝ × M) (θ : A) : ℝ := trace (D.metric p) (P.jet p θ).chi

/-- The trace-free part `χ - ½τγ`. -/
def chiHat (p : ℝ × M) (θ : A) : Form (ℝ × E) :=
  (P.jet p θ).chi - (tau P p θ / 2) • (P.jet p θ).gamma

/-- The screen vector `χZ = χ(ΠZ,·)^♯`. -/
def chiV (p : ℝ × M) (θ : A) (Z : ℝ × E) : ℝ × E := D.sharp p ((P.jet p θ).chi Z)

/-- The torsion as a screen vector, `(k(N,·)|_P + d_P log b)^♯`. -/
def zetaV (p : ℝ × M) (θ : A) : ℝ × E := D.sharp p (P.jet p θ).zeta

/-- An orthonormal frame of the screen. -/
structure ScreenFrame (p : ℝ × M) (θ : A) (e : Fin 2 → ℝ × E) : Prop where
  mem : ∀ B, e B ∈ screen P p θ
  ortho : ∀ B C, D.metric p (e B) (e C) = if B = C then 1 else 0

theorem proj_of_mem {X : ℝ × E} (hX : X ∈ screen P p θ) : P.proj p θ X = X :=
  Jet.Laws.proj_eq (j := P.jet p θ) hX.1 hX.2

section Pointwise

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

theorem proj_mem (X : ℝ × E) : P.proj p θ X ∈ screen P p θ :=
  ⟨(P.laws hp hθ).pair_T X,(P.laws hp hθ).pair_N X⟩

theorem mem_iff_proj {X : ℝ × E} : X ∈ screen P p θ ↔ P.proj p θ X = X :=
  ⟨proj_of_mem P,fun h => h ▸ proj_mem P hp hθ X⟩

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The screen metric is positive definite. -/
theorem screen_pos {X : ℝ × E} (hX : X ∈ screen P p θ) (hn : X ≠ 0) : 0 < D.metric p X X := by
  have h0 := ((mem_screen P hp hθ).mp hX).1
  have hs : 0 < D.slice p X.2 X.2 :=
    (D.riemannian p.1 hp).positive p.2 _ fun h => hn (Prod.ext h0 h)
  rwa [metric_slice D,h0,mul_zero,zero_add]

theorem exists_frame : ∃ e, ScreenFrame P p θ e := by
  let B : LinearMap.BilinForm ℝ (screen P p θ) :=
    (D.metric p).toBilinForm.restrict (screen P p θ)
  obtain ⟨c,hc⟩ := exists_ortho_frame (B := B) (fun X Y => (P.laws hp hθ).symm X.val Y.val)
    (fun X hX => screen_pos P hp hθ X.property fun h => hX (Subtype.ext h)) (screen_dim P hp hθ)
  exact ⟨fun B => (c B).val,fun B => (c B).property,hc⟩

namespace ScreenFrame

variable {P} {e : Fin 2 → ℝ × E} (h : ScreenFrame P p θ e)
include h

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] hp hθ in
theorem expand (a : Fin 2 → ℝ) (B : Fin 2) : D.metric p (∑ C, a C • e C) (e B) = a B := by
  rw [map_sum,sum_apply]
  simp only [map_smul,smul_apply,h.ortho,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The projection is the orthogonal expansion in any screen frame. -/
theorem proj (X : ℝ × E) : P.proj p θ X = ∑ B, D.metric p X (e B) • e B := by
  have hs := (P.laws hp hθ).symm
  have hd := screen_dim P hp hθ
  let v : Fin 2 → screen P p θ := fun B => ⟨e B,h.mem B⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha B
    have he : ∑ C, a C • e C = 0 := by
      have hv := congrArg (screen P p θ).subtype ha
      rwa [map_sum,map_zero] at hv
    have hz : D.metric p (∑ C, a C • e C) (e B) = 0 := by rw [he,map_zero]; rfl
    rwa [h.expand] at hz
  let c := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hd,Fintype.card_fin])
  let Y : screen P p θ := ⟨P.proj p θ X,proj_mem P hp hθ X⟩
  have hc (C) : ((c C : screen P p θ) : ℝ × E) = e C := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hY' : ∑ C, c.repr Y C • e C = P.proj p θ X := by
    have hY := congrArg (screen P p θ).subtype (c.sum_repr Y)
    rw [map_sum] at hY
    exact (Finset.sum_congr rfl fun C _ => by rw [← hc C]; rfl).trans hY
  have hr (B) : c.repr Y B = D.metric p X (e B) := by
    have h1 : D.metric p (P.proj p θ X) (e B) = c.repr Y B := by
      rw [← hY',h.expand]
    rw [← h1]
    have h2 := (P.laws hp hθ).proj_symm X (e B)
    change D.metric p (P.proj p θ X) (e B) = D.metric p X (P.proj p θ (e B)) at h2
    rw [h2,proj_of_mem P (h.mem B)]
  rw [← hY']
  exact Finset.sum_congr rfl fun B _ => by rw [hr]

/-- The trace of a screen form is the sum over any orthonormal frame. -/
theorem trace {F : Form (ℝ × E)} (hF : ∀ X Y, F (P.proj p θ X) Y = F X Y) :
    AngularGeometry.trace (D.metric p) F = ∑ B, F (e B) (e B) :=
  trace_eq (P.laws hp hθ).invertible (P.laws hp hθ).symm (h.proj hp hθ) hF

theorem tau : tau P p θ = ∑ B, (P.jet p θ).chi (e B) (e B) :=
  h.trace hp hθ (P.laws hp hθ).chi_proj_left

end ScreenFrame

/-- The trace-free part has trace zero. -/
theorem chiHat_trace : AngularGeometry.trace (D.metric p) (chiHat P p θ) = 0 := by
  obtain ⟨e,he⟩ := exists_frame P hp hθ
  have hl := P.laws hp hθ
  have hg (X Y : ℝ × E) : (P.jet p θ).gamma (P.proj p θ X) Y = (P.jet p θ).gamma X Y := by
    rw [Jet.gamma_apply,Jet.gamma_apply]
    exact congrArg (fun Z => (P.jet p θ).g Z _) (hl.proj_proj X)
  rw [he.trace hp hθ fun X Y => ?_]
  · have h1 (B) : (P.jet p θ).gamma (e B) (e B) = 1 := by
      rw [Jet.gamma_apply]
      change D.metric p (P.proj p θ (e B)) (P.proj p θ (e B)) = 1
      rw [proj_of_mem P (he.mem B),he.ortho,if_pos rfl]
    simp only [chiHat,sub_apply,smul_apply,h1,smul_eq_mul,mul_one,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,← he.tau hp hθ]
    ring
  · simp only [chiHat,sub_apply,smul_apply,hg]
    rw [show (P.jet p θ).chi (P.proj p θ X) Y = _ from hl.chi_proj_left X Y]

/-- `χZ` is the screen vector dual to `χ(ΠZ,·)`. -/
theorem chiV_pair (Z Y : ℝ × E) : D.metric p (chiV P p θ Z) Y = (P.jet p θ).chi Z Y :=
  (P.laws hp hθ).sharp_pair _ _

theorem chiV_mem (Z : ℝ × E) : chiV P p θ Z ∈ screen P p θ := by
  have hl := P.laws hp hθ
  refine (mem_iff_proj P hp hθ).mpr ?_
  exact hl.sharp_proj fun X => hl.chi_proj_right Z X

theorem chiV_proj (Z : ℝ × E) : chiV P p θ (P.proj p θ Z) = chiV P p θ Z :=
  congrArg (D.sharp p) (ContinuousLinearMap.ext ((P.laws hp hθ).chi_proj_left Z))

/-- `ζ(Y) = k(N,Y) + d log b(Y)` on the screen. -/
theorem zetaV_pair (Y : ℝ × E) : D.metric p (zetaV P p θ) Y = (P.jet p θ).zeta Y :=
  (P.laws hp hθ).sharp_pair _ _

theorem zetaV_mem : zetaV P p θ ∈ screen P p θ := by
  have hl := P.laws hp hθ
  exact (mem_iff_proj P hp hθ).mpr (hl.sharp_proj hl.zeta_proj)

/-- A screen vector is determined by its products with the screen. -/
theorem screen_ext {X Y : ℝ × E} (hX : X ∈ screen P p θ) (hY : Y ∈ screen P p θ)
    (h : ∀ Z ∈ screen P p θ, D.metric p X Z = D.metric p Y Z) : X = Y := by
  have hl := P.laws hp hθ
  refine hl.ext_screen (hX.1.trans hY.1.symm) (hX.2.trans hY.2.symm) fun Z => ?_
  exact h _ (proj_mem P hp hθ Z)

end Pointwise

end Curvature.Optical.PhaseSlab
