import Curvature.Wave.Coefficients
import Curvature.Wave.FrequencyCutoff
import Curvature.Wave.Multipliers
import Curvature.Wave.SmoothEvolution

/-!
# Euclidean evolution at each Sobolev order

Lemmas 18.25 and 18.26 use the same coefficient tuple and projection at
all orders. The lowering map preserves the physical function. The outer
projection acts on the entire spatial expression including the term B.

See `st:a3-linear-wave:support-independent`, `st:a3-linear-wave:euclidean`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ}

def Compatible (u : ∀ m : ℕ, H d q m) : Prop :=
  ∀ m : ℕ, lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (u (m+1)) = u m

namespace System.Bounded
open Multipliers (mulH)

variable (h : S.Bounded T lam Λ)

def principal (m : ℕ) (t : ℝ) :
    H d q ↑(m+1 : ℕ) →L[ℝ] H d q m :=
  (∑ j, (mulH m (h.a j m t)).comp (spatialPartial m j)) +
    (mulH m (h.b m t)).comp (lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)))

theorem principal_apply (m : ℕ) (t : ℝ) (u : H d q ↑(m+1 : ℕ)) :
    h.principal m t u =
      (∑ j, mulH m (h.a j m t) (spatialPartial m j u)) +
        mulH m (h.b m t) (lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) u) := by
  simp only [principal,add_apply, sum_apply,
    ContinuousLinearMap.comp_apply]

def solves (P : Cutoff) (m : ℕ) (t : ℝ) (U : H d q ↑(m+1 : ℕ)) (V F : H d q m) : Prop :=
  mulH m (h.a₀ m t) V + P.H m (h.principal m t (P.H ↑(m+1 : ℕ) U)) = F

theorem solves_iff (P : Cutoff) (m : ℕ) (t : ℝ)
    (U : H d q ↑(m+1 : ℕ)) (V F : H d q m) :
    h.solves P m t U V F ↔
      mulH m (h.a₀ m t) V + P.H m
        ((∑ j, mulH m (h.a j m t) (spatialPartial m j (P.H ↑(m+1 : ℕ) U))) +
          mulH m (h.b m t) (lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (P.H ↑(m+1 : ℕ) U))) = F := by
  exact iff_of_eq (congrArg (fun w => mulH m (h.a₀ m t) V + P.H m w = F)
    (h.principal_apply m t (P.H ↑(m+1 : ℕ) U)))

theorem unprojected (m : ℕ) (t : ℝ) (U : H d q ↑(m+1 : ℕ)) (V F : H d q m) :
    h.solves none m t U V F ↔ mulH m (h.a₀ m t) V + h.principal m t U = F := Iff.rfl

end System.Bounded
end Curvature.Wave
