import Curvature.Harmonic.Localization
import Curvature.Harmonic.DifferenceBounds

/-!
# Whole-space representatives over one neighbourhood

For `sc:harmonic:ricci-flat-smooth` the domain of agreement and the cutoff
are fixed before taking any of the three coordinate differences. The
first step uses one bound for all nine equations.
-/

open Filter MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

/-- At step n+1 the known order of the field is n+2. -/
structure LocalData (n : ℕ) (V : Region₃) (g : X 3 → Mat 3)
    (P : X 3 → Jet 3) (K : X 3 → Fin 3 → Jet 3) where
  u : Fin 3 → Fin 3 → Scalar
  F : Fin 3 → Fin 3 → Fin 3 → Scalar
  H : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Scalar
  jet : ∀ i j, Jet₂ (u i j) (F i j) (H i j)
  regular : ∀ i j, Regular (n+2) (u i j)
  first : ∀ i j a, Regular (n+1) (F i j a)
  second : ∀ i j a b, Regular n (H i j a b)
  value_eq : ∀ i j, u i j =ᵐ[Weighted.vol V] fun x => g x i j
  first_eq : ∀ i j a, F i j a =ᵐ[Weighted.vol V] fun x => P x a i j
  second_eq : ∀ i j a b, H i j a b =ᵐ[Weighted.vol V] fun x => K x a b i j

namespace LocalData

variable {n : ℕ} {V : Region₃} {g : X 3 → Mat 3} {P : X 3 → Jet 3}
    {K : X 3 → Fin 3 → Jet 3} (d : LocalData n V g P K)

/-- The weak Hessian of the cutoff times the highest difference. -/
def localized (η : Scalar) (e : Fin 3) (h : ℝ) (i j : Fin 3) :=
  cutoffSecond η (delta e h (n+1) (d.u i j)) (fun a => delta e h (n+1) (d.F i j a))
    (fun a b => delta e h (n+1) (d.H i j a b))

def total (η : Scalar) (e : Fin 3) (h : ℝ) : ℝ :=
  ∑ i, ∑ j, secondSize (d.localized η e h i j)

theorem le_total (η : Scalar) (e : Fin 3) (h : ℝ) (i j : Fin 3) :
    secondSize (d.localized η e h i j) ≤ d.total η e h := by
  have hn (a b) : 0 ≤ secondSize (d.localized η e h a b) := by
    unfold secondSize
    positivity
  exact (Finset.single_le_sum (f := fun b => secondSize (d.localized η e h i b))
    (fun b _ => hn i b) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun a => ∑ b, secondSize (d.localized η e h a b))
      (fun a _ => Finset.sum_nonneg fun b _ => hn a b) (Finset.mem_univ i))

end LocalData
end Curvature.RicciCoordinates.Difference
