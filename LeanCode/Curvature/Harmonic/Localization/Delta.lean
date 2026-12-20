import Curvature.Harmonic.Difference
import Curvature.Extension.Classical.Translation.Weak

/-!
# Weak derivatives of forward differences

In `sc:harmonic:ricci-flat-smooth`, translation of the test commutes with
each weak derivative. This step uses a fixed step size, without a bound
uniform as the step tends to zero.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.RicciCoordinates.Difference

open Sobolev (HasWeakDeriv)

variable {f g : Scalar} {F : Fin 3 → Scalar} {J : Fin 3 → Fin 3 → Scalar}

theorem memLp_delta {p : ℝ≥0∞} (hf : MemLp f p volume) (e : Fin 3) (h : ℝ) (j : ℕ) :
    MemLp (delta e h j f) p volume := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [delta_succ]
    exact ((ih.comp_measurePreserving (measurePreserving_add_right volume (h • axis e))).sub
      ih).const_mul h⁻¹

theorem weak_delta {vs : List (X 3)} (hd : HasWeakDeriv volume ⊤ vs f g)
    (e : Fin 3) (h : ℝ) (j : ℕ) :
    HasWeakDeriv volume ⊤ vs (delta e h j f) (delta e h j g) := by
  induction j with
  | zero => exact hd
  | succ j ih =>
    have ht := Extension.Classical.translated_weak (h • axis e) ih
    rw [delta_succ, delta_succ]
    unfold diff
    simpa only [smul_eq_mul, neg_one_mul, sub_eq_add_neg] using!
      (ht.add (ih.smul (-1))).smul h⁻¹

theorem Jet₂.delta (w : Jet₂ f F J) (e : Fin 3) (h : ℝ) (j : ℕ) :
    Jet₂ (delta e h j f) (fun a => delta e h j (F a)) (fun a b => delta e h j (J a b)) :=
  ⟨memLp_delta w.mem e h j, fun a => memLp_delta (w.first a) e h j,
    fun a b => memLp_delta (w.second a b) e h j, fun a => weak_delta (w.weak₁ a) e h j,
    fun a b => weak_delta (w.weak₂ a b) e h j⟩

end Curvature.RicciCoordinates.Difference
