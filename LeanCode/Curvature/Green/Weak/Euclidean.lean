import Curvature.Sobolev.Multinomial

/-!
# Integer norms on Euclidean open sets

The open-set convention of `st:green:conventions` (3) sums the L²
norms of the scalar weak partials. Each multi-index occurs exactly
once. The value in the zero slot is the original scalar class.
-/

open Filter MeasureTheory Module Set TopologicalSpace
noncomputable section

namespace Curvature.Green.Euclidean

open Sobolev (Domain MultiIndex indices HasWeakPartial HasWeakDeriv)

variable {d m : ℕ} {Ω : Opens (Domain d)} {f f' : Domain d → ℝ}

/-- Representatives of all the weak partials up to an integer order. -/
structure Partials (m : ℕ) (Ω : Opens (Domain d)) (f : Domain d → ℝ) where
  D : MultiIndex d → Domain d → ℝ
  weak : ∀ α ∈ indices d m, HasWeakPartial Ω α f (D α)
  two : ∀ α ∈ indices d m, MemLp (D α) 2 (volume.restrict (Ω : Set (Domain d)))

def Partials.norm (u : Partials m Ω f) : ℝ :=
  ∑ α ∈ indices d m, (eLpNorm (u.D α) 2 (volume.restrict (Ω : Set (Domain d)))).toReal

theorem Partials.zero (u : Partials m Ω f) :
    f =ᵐ[volume.restrict (Ω : Set (Domain d))] u.D 0 :=
  (Sobolev.weakPartial_zero_iff.mp (u.weak 0 (by simp))).2

theorem Partials.norm_congr (u : Partials m Ω f) (v : Partials m Ω f')
    (he : f =ᵐ[volume.restrict (Ω : Set (Domain d))] f') : u.norm = v.norm := by
  apply Finset.sum_congr rfl
  intro α hα
  have hh := (HasWeakDeriv.congr (u.weak α hα) he EventuallyEq.rfl).unique (v.weak α hα)
  rw [eLpNorm_congr_ae hh]

end Curvature.Green.Euclidean
