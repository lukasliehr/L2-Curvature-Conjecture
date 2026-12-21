import Curvature.Harmonic.Exterior.Low.Arrays
import Curvature.Harmonic.Exterior.Induction.Basic

/-!
# Ordered derivatives on the compact annulus

In Proposition 17.68 the norm for the first derivative field is
controlled by the next classical array of the original field. The
new component may be moved across the whole tuple since the field
is smooth on an open neighbourhood of the annulus.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (Region vol exterior StringIndex directions)
open Sobolev (directional axis)
open Sobolev.Morrey (supSize)
open Extension.Ball.Density (D₁)
open LimitNotation (classicalArray cSize)
open Calculus.ProductDerivative (Field)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f : X → E} {x : X} {R T D : ℝ} {q j : ℕ}

def annulus (R T : ℝ) : Set X := {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ T}

theorem annulus_compact (R T : ℝ) : IsCompact (annulus R T) := by
  apply (isCompact_closedBall (0:X) T).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  · exact fun _ hx => mem_closedBall_zero_iff.mpr hx.2

theorem directional_proj {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hs : ContDiffOn ℝ ∞ f Ω) (L : E →L[ℝ] B) (l : List X) :
    EqOn (directional l (L ∘ f)) (L ∘ directional l f) Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons v l ih =>
    intro x hx
    have hc : ContDiffOn ℝ 1 (directional l f) Ω := by
      simpa only [Nat.cast_one] using Sobolev.directional_contDiffOn (k := 1) (vs := l)
        Ω.isOpen (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (1+l.length))) le_rfl
    have hd := (hc.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    change fderiv ℝ (directional l (L ∘ f)) x v = _
    rw [(ih.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)).fderiv_eq,
      (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl

private theorem directional_last (l : List X) (v : X) (f : X → E) :
    directional (l ++ [v]) f = directional l (fun x => fderiv ℝ f x v) := by
  induction l with
  | nil => rfl
  | cons u l ih => simp only [List.cons_append,directional,ih]

theorem directional_first (hs : ContDiffOn ℝ ∞ f Ω) (hx : x ∈ Ω) (l : List X) (i : Fin 3) :
    directional l (D₁ f) x i = directional (axis i :: l) f x := by
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => E) i
  have he := directional_proj (first_smooth hs) L l hx
  change directional l (fun x => fderiv ℝ f x (axis i)) x = _ at he
  refine he.symm.trans ?_
  rw [← directional_last]
  exact Sobolev.directional_perm Ω.isOpen
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (l ++ [axis i]).length)) le_rfl
    (List.perm_append_comm (l₁ := l) (l₂ := [axis i])) hx

theorem classical_first (hs : ContDiffOn ℝ ∞ f Ω) (hx : x ∈ Ω) (j : ℕ) :
    ‖classicalArray j (D₁ f) x‖ = ‖classicalArray (j+1) f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [LimitNotation.classicalArray_sq,LimitNotation.classicalArray_sq,
    ← (Fin.consEquiv (fun _ : Fin (j+1) => Fin 3)).sum_comp,Fintype.sum_prod_type]
  simp only [Sobolev.gradient_norm_sq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  rw [directional_first hs hx]
  simp [directions,Fin.consEquiv,List.ofFn_succ,axis]

theorem annulus_cSize (hs : ContDiffOn ℝ ∞ f Ω) (ha : annulus R T ⊆ Ω) (q : ℕ) :
    cSize (annulus R T) q f < ⊤ := by
  have hc := annulus_compact R T
  have hh := hc.isClosed.closure_eq
  exact LimitNotation.cSize_lt_top (hh.symm ▸ hc)
    (LimitNotation.extendsToClosure_of_smooth Ω.isOpen (by rwa [hh])
      (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)))

theorem array_bound {A : Set X} (hx : x ∈ A) (hj : j ≤ q) :
    ‖classicalArray j f x‖ₑ ≤ cSize A q f :=
  (le_iSup₂ (f := fun x (_ : x ∈ A) => ‖classicalArray j f x‖ₑ) x hx).trans
    (Finset.single_le_sum (f := fun k => supSize A (classicalArray k f))
      (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

end Curvature.Harmonic.ExteriorChart
