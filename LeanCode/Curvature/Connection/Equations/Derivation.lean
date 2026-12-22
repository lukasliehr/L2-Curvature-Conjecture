import Curvature.Connection.Setting.Operators
import Mathlib.RingTheory.Derivation.Basic

/-!
# Scalar frame derivations

Lemma `st:fd040-1:derivation`. Smooth real functions, with their open
extensions at a face, form a real subalgebra of all functions. A smooth
vector field acts on it as a derivation. All later identities between
connection entries are computed in this commutative algebra, so product
rules need no further regularity hypotheses.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth real functions inside the pointwise algebra of all functions. -/
def smoothAlgebra (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Subalgebra ℝ (M → ℝ) where
  carrier := {f | SmoothScalar I f}
  mul_mem' hf hh := hf.mul hh
  add_mem' hf hh := hf.add hh
  algebraMap_mem' r := SmoothScalar.constant r

variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] {X : ∀ p : M, TangentSpace I p}
    {f h : M → ℝ}

theorem action_add (hf : SmoothScalar I f) (hh : SmoothScalar I h) (p : M) :
    D I X (fun q => f q + h q) p = D I X f p + D I X h p := by
  rw [D, mvfderiv_fun_add (hf.mdifferentiable p) (hh.mdifferentiable p), add_apply]
  rfl

/-- The product rule, also in directions transverse to a face. -/
theorem action_mul (hf : SmoothScalar I f) (hh : SmoothScalar I h) (p : M) :
    D I X (fun q => f q * h q) p = D I X f p * h p + f p * D I X h p := by
  rw [D, mvfderiv_fun_mul (hf.mdifferentiable p) (hh.mdifferentiable p), add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (h p)]
  rfl

omit [IsManifold I 1 M] in
theorem action_const (c : ℝ) (p : M) : D I X (fun _ => c) p = 0 := by
  rw [D, mvfderiv_const, zero_apply]

theorem action_smul (hf : SmoothScalar I f) (c : ℝ) (p : M) :
    D I X (fun q => c * f q) p = c * D I X f p := by
  rw [action_mul (SmoothScalar.constant c) hf, action_const, zero_mul, zero_add]

/-- A scalar times a smooth array, entrywise. -/
theorem action_array {ι : Type*} {u : M → ι → ℝ} (hf : SmoothScalar I f)
    (hu : ∀ i, SmoothScalar I fun q => u q i) (p : M) :
    entries (D I X) (fun q => f q • u q) p = D I X f p • u p + f p • entries (D I X) u p :=
  funext fun i => action_mul hf (hu i) p

/-- The derivation of the smooth algebra given by a smooth vector field. -/
def derivation (hX : SmoothField I X) : Derivation ℝ (smoothAlgebra I M) (smoothAlgebra I M) :=
  Derivation.mk'
    { toFun := fun f => ⟨D I X f.1, f.2.directional hX⟩
      map_add' := fun f h => Subtype.ext (funext (action_add f.2 h.2))
      map_smul' := fun c f => Subtype.ext (funext (action_smul f.2 c)) }
    fun f h => Subtype.ext (funext fun p => (action_mul f.2 h.2 p).trans <| by
      change _ = f.1 p * D I X h.1 p + h.1 p * D I X f.1 p
      ring)

theorem derivation_apply (hX : SmoothField I X) (f : smoothAlgebra I M) (p : M) :
    (derivation hX f).1 p = D I X f.1 p := rfl

/-- Real linearity on finite combinations of smooth functions. -/
theorem action_linear {ι : Type*} (s : Finset ι) (c : ι → ℝ) {u : ι → M → ℝ}
    (hu : ∀ i, SmoothScalar I (u i)) (p : M) :
    D I X (fun q => ∑ i ∈ s, c i * u i q) p = ∑ i ∈ s, c i * D I X (u i) p := by
  classical
  have hs (i : ι) := (SmoothScalar.constant (I := I) (c i)).mul (hu i)
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, action_const]
  | insert i s hi ih =>
    have ht := SmoothScalar.sum s hs
    simp only [Finset.sum_insert hi]
    rw [action_add (hs i) ht, ih, action_smul (hu i)]

end Curvature.Connection
