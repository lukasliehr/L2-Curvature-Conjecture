import Curvature.Sharp.Frame.Time.Metric
import Curvature.Sharp.Frame.Time.Permutation

/-!
# Parallel-frame time connection

Condition (P2) of `st:sharp-b:setting`. The time connection is
intrinsic to the restricted smooth field. The derivative in the
parallel frame determines its value in every tensor rank, without
an independent linearity or locality assumption.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

variable {K T t : ℝ} {p q p' q' : ℕ}

namespace TimeConnection

variable {A : Slab K T} (D : TimeConnection A) {U V : SlabField p q}

theorem components_formula (hU : Smooth T U) (ht : t ∈ Icc 0 T) (x : X) :
    derivWithin (fun s => components (A.e s x) p q (U (s,x))) (Icc 0 T) t =
      components (A.e t x) p q (D.D U (t,x)) :=
  (D.components_time hU ht x).derivWithin (uniqueDiffOn_Icc A.time.1 _ ht)

theorem congr (hU : Smooth T U) (hV : Smooth T V)
    (he : EqOn U V (Icc 0 T ×ˢ univ)) :
    EqOn (D.D U) (D.D V) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  apply (components (A.e t x) p q).injective
  rw [← D.components_formula hU ht,← D.components_formula hV ht]
  exact derivWithin_congr (fun s hs =>
    congrArg (components (A.e s x) p q) (he (show (s,x) ∈ Icc 0 T ×ˢ univ from ⟨hs,trivial⟩)))
    (congrArg (components (A.e t x) p q) (he (show (t,x) ∈ Icc 0 T ×ˢ univ from ⟨ht,trivial⟩)))

theorem linear (hU : Smooth T U) (hV : Smooth T V) (c d : ℝ) :
    EqOn (D.D (c • U + d • V)) (c • D.D U + d • D.D V) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  exact (D.add (hU.smul c) (hV.smul d) ht x).trans
    (congrArg₂ (· + ·) (D.smul hU c ht x) (D.smul hV d ht x))

theorem time_connection (hU : Smooth T U) (ht : t ∈ Icc 0 T) (x : X) :
    HasDerivWithinAt (fun s => components (A.e s x) p q (U (s,x)))
      (components (A.e t x) p q (D.D U (t,x))) (Icc 0 T) t ∧
    ∀ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)),
      D.D (SlabField.perm σ τ ∘ U) (t,x) = SlabField.perm σ τ (D.D U (t,x)) :=
  ⟨D.components_time hU ht x,fun σ τ => D.commute hU σ τ ht x⟩

end TimeConnection
end Curvature.Sharp.Frame
