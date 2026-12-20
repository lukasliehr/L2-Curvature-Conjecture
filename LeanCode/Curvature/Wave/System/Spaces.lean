import Curvature.Wave.System.Basic
import Curvature.Sobolev.WeakDerivative
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Slice spaces for the symmetric system

Definition 18.5 (`st:wave:system-setting`). The graph of the weak derivatives
has its Euclidean product norm. The value coordinate determines every other
coordinate as an almost-everywhere class for the restricted volume measure.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped RealInnerProductSpace Distributions

noncomputable section

namespace Curvature.Wave

variable {d q : ℕ}

/-- Vector-valued real square-integrable classes on a spatial set. -/
abbrev SliceL2 (Ω : Set (Eucl d)) (q : ℕ) := Lp (Eucl q) 2 (volume.restrict Ω)

theorem sliceL2_norm {Ω : Set (Eucl d)} (u : SliceL2 Ω q) :
    ‖u‖ = Real.sqrt (∫ x in Ω, ‖u x‖ ^ 2) := by
  have he : ‖u‖ ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

/-- Norm derivative in the spatial class, within the interval at both caps. -/
structure SliceC1 (T : ℝ) {Ω : Set (Eucl d)} (u : ℝ → SliceL2 Ω q) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  derivative : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (derivWithin u (Icc 0 T) t) (Icc 0 T) t
  derivative_cont : ContinuousOn (derivWithin u (Icc 0 T)) (Icc 0 T)

section Graph

open Curvature.Sobolev

variable {Ω : Opens (Eucl d)} {f g f' g' : Eucl d → Eucl q} {vs : List (Eucl d)}

private theorem weak_add (hf : HasWeakDeriv volume Ω vs f f') (hg : HasWeakDeriv volume Ω vs g g') :
    HasWeakDeriv volume Ω vs (f + g) (f' + g') := by
  refine ⟨hf.source.add hg.source, hf.target.add hg.target, fun φ => ?_⟩
  simp only [Pi.add_apply, smul_add, integral_add (integrable_test_smul hf.target φ)
    (integrable_test_smul hg.target φ), integral_add (integrable_test_smul hf.source _)
    (integrable_test_smul hg.source _), hf.equation, hg.equation]

private theorem weak_smul (c : ℝ) (hf : HasWeakDeriv volume Ω vs f f') :
    HasWeakDeriv volume Ω vs (c • f) (c • f') := by
  refine ⟨hf.source.smul c, hf.target.smul c, fun φ => ?_⟩
  simp only [Pi.smul_apply, smul_comm _ c, integral_smul, hf.equation]

/-- Index `none` stores the value and `some j` the weak partial in coordinate `j`. -/
abbrev SliceTuple (Ω : Opens (Eucl d)) (q : ℕ) :=
  PiLp 2 (fun _ : Option (Fin d) => SliceL2 (Ω : Set (Eucl d)) q)

/-- Real $H^1$ on an arbitrary spatial open set, as the graph in a finite
Hilbert product of restricted $L^2$ spaces. -/
def sliceH1 (Ω : Opens (Eucl d)) (q : ℕ) : Submodule ℝ (SliceTuple Ω q) where
  carrier := {u | ∀ j, HasWeakDeriv volume Ω [EuclideanSpace.single j 1] (u none) (u (some j))}
  zero_mem' := by
    intro j
    have hz : HasWeakDeriv volume Ω [EuclideanSpace.single j 1]
        (fun _ => (0 : Eucl q)) (fun _ => (0 : Eucl q)) :=
      ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ => by simp⟩
    exact hz.congr (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm
  add_mem' := by
    intro u v hu hv j
    exact (weak_add (hu j) (hv j)).congr (Lp.coeFn_add _ _).symm (Lp.coeFn_add _ _).symm
  smul_mem' := by
    intro c u hu j
    exact (weak_smul c (hu j)).congr (Lp.coeFn_smul c _).symm (Lp.coeFn_smul c _).symm

theorem sliceH1_norm_sq (u : sliceH1 Ω q) :
    ‖u‖ ^ 2 = ‖u.val none‖ ^ 2 + ∑ j : Fin d, ‖u.val (some j)‖ ^ 2 := by
  rw [Submodule.coe_norm, PiLp.norm_sq_eq_of_L2, Fintype.sum_option]

theorem sliceH1_ext {u v : sliceH1 Ω q} (h : u.val none = v.val none) : u = v := by
  apply Subtype.ext
  apply PiLp.ext
  rintro (_ | j)
  · exact h
  · have hu : HasWeakDeriv volume Ω [EuclideanSpace.single j 1] (u.val none) (u.val (some j)) :=
      u.property j
    rw [h] at hu
    exact Lp.ext (hu.unique (v.property j))

end Graph

section Slices

variable {Ω : Set (Eucl d)} {U V : Point d → Eucl q} {t : ℝ}

/-- The two densities for a slice only depend on the class on that slice.
No common exceptional set over all times is required. -/
theorem System.slice_congr (S : System d q)
    (h : (fun x => U (t, x)) =ᵐ[volume.restrict Ω] (fun x => V (t, x))) :
    ((fun x => S.energy U (t, x)) =ᵐ[volume.restrict Ω] fun x => S.energy V (t, x)) ∧
    ∀ j, (fun x => S.flux U j (t, x)) =ᵐ[volume.restrict Ω] fun x => S.flux V j (t, x) := by
  constructor
  · filter_upwards [h] with x hx
    simp only [System.energy, hx]
  · intro j
    filter_upwards [h] with x hx
    simp only [System.flux, hx]

theorem System.coneEnergy_congr (S : System d q) {R v : ℝ} {x₀ : Eucl d}
    (h : (fun x => U (t, x)) =ᵐ[volume.restrict (ball x₀ (R - v * t))] fun x => V (t, x)) :
    S.coneEnergy U R v x₀ t = S.coneEnergy V R v x₀ t :=
  integral_congr_ae (S.slice_congr h).1

theorem forceSize_eq_slice_norm {F : Point d → Eucl q} {R v : ℝ} {x₀ : Eucl d}
    {f : SliceL2 (ball x₀ (R - v * t)) q}
    (h : (fun x => F (t, x)) =ᵐ[volume.restrict (ball x₀ (R - v * t))] f) :
    forceSize F R v x₀ t = ‖f‖ := by
  rw [forceSize, sliceL2_norm]
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

end Slices
end Curvature.Wave
