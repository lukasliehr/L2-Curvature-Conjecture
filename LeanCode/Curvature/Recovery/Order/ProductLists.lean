import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi

/-!
# Fixed lists of products

A finite sum of products of entries whose coefficients are chosen before the data is the image of
the array of all these products under a fixed linear map. Such a map exists as soon as the sum,
as a function of the values of the arrays, belongs to the product of the real spans of the
entries. This is the form of the source classes in `st:a25-spatial-recovery:identity` and
`st:fd175-1:A0-source`.
-/

open Set
noncomputable section

namespace Curvature.Recovery

variable {Z κ κ' o : Type*}

/-- All products of an entry of `U` and an entry of `V`. -/
def tensorField (U : Z → κ → ℝ) (V : Z → κ' → ℝ) (p : Z) (a : κ × κ') : ℝ := U p a.1 * V p a.2

/-- Two arrays as one. -/
def joined (U : Z → κ → ℝ) (V : Z → κ' → ℝ) (p : Z) : κ ⊕ κ' → ℝ := Sum.elim (U p) (V p)

/-- The real span of the entries of an array. -/
def coordinates (U : Z → κ → ℝ) : Submodule ℝ (Z → ℝ) :=
  Submodule.span ℝ (range fun (b : κ) p => U p b)

theorem entry_mem (U : Z → κ → ℝ) (b : κ) : (fun p => U p b) ∈ coordinates U :=
  Submodule.subset_span ⟨b,rfl⟩

theorem coordinates_le {U : Z → κ → ℝ} {S : Submodule ℝ (Z → ℝ)}
    (h : ∀ b, (fun p => U p b) ∈ S) : coordinates U ≤ S :=
  Submodule.span_le.mpr (range_subset_iff.mpr h)

theorem coordinates_sup (U : Z → κ → ℝ) (V : Z → κ' → ℝ) :
    coordinates U ⊔ coordinates V ≤ coordinates (joined U V) :=
  sup_le (coordinates_le fun b => entry_mem (joined U V) (.inl b))
    (coordinates_le fun b => entry_mem (joined U V) (.inr b))

theorem coordinates_mul (U : Z → κ → ℝ) (V : Z → κ' → ℝ) :
    coordinates U * coordinates V ≤ coordinates (tensorField U V) := by
  rw [coordinates,coordinates,Submodule.span_mul_span,Submodule.span_le]
  rintro _ ⟨_,⟨b,rfl⟩,_,⟨b',rfl⟩,rfl⟩
  exact entry_mem (tensorField U V) (b,b')

/-- An array with entries in the span is a fixed linear image. -/
theorem exists_linear [Fintype κ] {U : Z → κ → ℝ} {W : Z → o → ℝ}
    (h : ∀ b, (fun p => W p b) ∈ coordinates U) :
    ∃ Φ : (κ → ℝ) →ₗ[ℝ] o → ℝ, ∀ p, W p = Φ (U p) := by
  choose c hc using fun b => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (h b)
  refine ⟨LinearMap.pi fun b => ∑ i, c b i • LinearMap.proj i,fun p => funext fun b => ?_⟩
  rw [LinearMap.pi_apply,LinearMap.sum_apply]
  have h := congrFun (hc b) p
  rw [Finset.sum_apply] at h
  exact h.symm

end Curvature.Recovery
