import Curvature.Sequence.Bundle.Components
import Curvature.Sequence.Bundle.Derivative
import Curvature.Sequence.Bundle.Norm

/-!
# Bundle-valued covariant derivatives of arbitrary order

Definition 8.7. The result at each stage is a smooth field of
multilinear maps, with the original vector bundle as the output.
Currying the leading slot gives the connection in a vector direction.
The empty tuple identifies the first step with the given connection.

See `st:sequence:bundle-setting`.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle

open Atlas Function

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
local notation "I" => 𝓘(ℝ,E)
variable {i : ℕ} {p : M} {O : Set M} {g : BilinearField 𝓘(ℝ,E) M}
    {D : CovariantDerivative 𝓘(ℝ,E) A V}
variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
    {U : Field E V i} (hg : SmoothMetric 𝓘(ℝ,E) g) (D : CovariantDerivative 𝓘(ℝ,E) A V)

variable (hU : Regular A ∞ O U) (ho : IsOpen O)

/-- Evaluate the new slot on a vector field. -/
def cov (hU : Regular A ∞ O U) (ho : IsOpen O) (X : Vector E M) : Field E V i :=
  fun p => (derivative hg D hU ho p).curryLeft (X p)

theorem cov_apply (hp : p ∈ O) (X : Vector E M) (Y : Fin i → Vector E M)
    (hy : ∀ j, SmoothOn (Y j) O) :
    eval (cov hg D hU ho X) Y p = D (eval U Y) p (X p) -
      ∑ j : Fin i, eval U (update Y j (hg.cov X (Y j))) p := by
  change derivative hg D hU ho p (Fin.cons (X p) (fun j => Y j p)) = _
  rw [derivative_apply hg D hU ho hp _ _ hy]
  simp only [rate,eval,update_at,SmoothMetric.cov]

theorem cov_regular (hD : Current.SmoothConnection D) {X : Vector E M} (hX : SmoothOn X O) :
    Regular A ∞ O (cov hg D hU ho X) := by
  intro W hs hw Y hy
  let Z : Fin (i+1) → Vector E M := Fin.cons X Y
  have hz : ∀ j, SmoothOn (Z j) W := by
    intro j
    cases j using Fin.cases with
    | zero => simpa [Z] using hX.mono hs
    | succ j => simpa [Z] using hy j
  apply (derivative_regular hg D hU ho hD W hs hw Z hz).congr
  intro p _
  apply congrArg (TotalSpace.mk' A p)
  apply congrArg (derivative hg D hU ho p)
  funext j
  cases j using Fin.cases <;> simp [Z]

theorem derivative_congr {W : Set M} {U' : Field E V i} (hU' : Regular A ∞ W U')
    (hw : IsOpen W) (hp : p ∈ O) (hp' : p ∈ W) (he : ∀ᶠ q in 𝓝 p, U q = U' q) :
    derivative hg D hU ho p = derivative hg D hU' hw p := by
  ext v
  rw [derivative_formula hg D hU ho hp,derivative_formula hg D hU' hw hp']
  let Y : Fin i → Vector E M := fun j => extend p (v j.succ)
  have he' : ∀ᶠ q in 𝓝 p, eval U Y q = eval U' Y q :=
    he.mono (fun q h => congrArg (fun z : Form (TangentSpace I q) (V q) i => z (fun j => Y j q)) h)
  have hm := mem_chart_source E p
  have hc := (chartAt E p).open_source
  have hf := ((hU _ (inter_subset_left (t := (chartAt E p).source)) (ho.inter hc) Y
    (fun j => (extend_smooth _).mono inter_subset_right)).contMDiffAt
    ((ho.inter hc).mem_nhds ⟨hp,hm⟩)).mdifferentiableAt (by simp)
  have hf' := ((hU' _ (inter_subset_left (t := (chartAt E p).source)) (hw.inter hc) Y
    (fun j => (extend_smooth _).mono inter_subset_right)).contMDiffAt
    ((hw.inter hc).mem_nhds ⟨hp',hm⟩)).mdifferentiableAt (by simp)
  have hd := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hf hf' univ_mem he'
  unfold rate
  have h₀ : U p = U' p := he.self_of_nhds
  rw [h₀,hd]

/-- Every step of the iteration differentiates all preceding cotangent
slots. The new direction is always placed first. -/
def jets (hD : Current.SmoothConnection D) {s : ∀ p : M, V p}
    (hs : ContMDiff I ((I).prod 𝓘(ℝ,A)) ∞ (T% s)) :
    (j : ℕ) → {U : Field E V j // Regular A ∞ univ U}
  | 0 => ⟨scalar E s,(regular_scalar isOpen_univ).mpr hs.contMDiffOn⟩
  | j+1 => let u := jets hD hs j
           ⟨derivative hg D u.property isOpen_univ,
             derivative_regular hg D u.property isOpen_univ hD⟩

variable (hD : Current.SmoothConnection D) {s : ∀ p : M, V p}
    (hs : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,A)) ∞ (T% s))

theorem jets_zero : (jets hg D hD hs 0).val = scalar E s := rfl

theorem jets_succ (j : ℕ) :
    (jets hg D hD hs (j+1)).val = derivative hg D (jets hg D hD hs j).property isOpen_univ := rfl

theorem jets_one (p : M) (v : TangentSpace I p) : (jets hg D hD hs 1).val p ![v] = D s p v :=
  derivative_scalar hg D isOpen_univ (mem_univ _) hs.contMDiffOn v

end Curvature.Sequence.Bundle
