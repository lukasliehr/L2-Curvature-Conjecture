import Curvature.Analysis.CalderonZygmund.Frozen.Sandwich
import Curvature.Analysis.CalderonZygmund.Frozen.Pull

/-!
# The frozen formula and its norm

Compose each scalar operator with the two coordinate changes and
multiply on the two matrix slots. The determinant factors cancel
before estimating the matrix operator on the full array.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

section Components

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

def combination (P : Mat 3 ℝ) (i j : Fin 3) (f : Fin 3 → Fin 3 → Scalar q) :=
  ∑ a : Fin 3 × Fin 3, ((P i a.1 * P a.2 j : ℝ) : ℂ) • f a.1 a.2

omit [Fact (1 ≤ q)] in
theorem combination_ae (P : Mat 3 ℝ) (i j : Fin 3) (f : Fin 3 → Fin 3 → Scalar q) :
    ⇑(combination P i j f) =ᵐ[volume]
      fun x => sandwich P (pack (fun k l => f k l) x) (i,j) := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  have he (a : Fin 3 × Fin 3) :=
    Lp.coeFn_smul ((P i a.1 * P a.2 j : ℝ) : ℂ) (f a.1 a.2)
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact Finset.sum_congr rfl fun a _ => hx a

abbrev Family (q : ℝ≥0∞) [Fact (1 ≤ q)] := Fin 3 → Fin 3 → Scalar q →L[ℂ] Scalar q

namespace Data
variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

variable (F : Family q)

def components (i j : Fin 3) : Scalar q →L[ℂ] Scalar q :=
  ∑ a : Fin 3 × Fin 3, ((h.root⁻¹ i a.1 * h.root⁻¹ a.2 j : ℝ) : ℂ) •
    (pull h.coordinates.symm q ∘L F a.1 a.2 ∘L pull h.coordinates q)

theorem components_apply (i j : Fin 3) (f : Scalar q) :
    h.components F i j f = combination h.root⁻¹ i j (fun k l =>
      pull h.coordinates.symm q (F k l (pull h.coordinates q f))) := by
  simp only [components,combination,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply]

def array (f : Scalar q) := pack (fun i j => h.components F i j f)

theorem array_mem (f : Scalar q) : MemLp (h.array F f) q volume :=
  memLp_piLp_iff.mpr (fun k => Lp.memLp (h.components F k.1 k.2 f))

theorem formula (f : Scalar q) :
    h.array F f =ᵐ[volume] fun x => sandwich h.root⁻¹
      (pack (fun i j => F i j (pull h.coordinates q f)) (h.coordinates.symm x)) := by
  let G := fun i j => F i j (pull h.coordinates q f)
  let W := fun i j => pull h.coordinates.symm q (G i j)
  have he (i j : Fin 3) : ⇑(h.components F i j f) =ᵐ[volume]
      fun x => sandwich h.root⁻¹ (pack (fun k l => W k l) x) (i,j) := by
    rw [components_apply]
    exact combination_ae _ _ _ _
  have hh (i j) := pull_ae h.coordinates.symm (G i j)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hh i))] with x hx hx'
  have ha : pack (fun k l => W k l) x = pack (fun k l => G k l) (h.coordinates.symm x) :=
    PiLp.ext fun a => hx' a.1 a.2
  rw [← ha]
  exact PiLp.ext fun a => hx a.1 a.2

theorem estimate {C : ℝ≥0∞}
    (ht : ∀ g : Scalar q, eLpNorm (pack (fun i j => F i j g)) q volume ≤ C * ‖g‖ₑ)
    (f : Scalar q) :
    eLpNorm (h.array F f) q volume ≤ ENNReal.ofReal lam⁻¹ * C * ‖f‖ₑ := by
  let G := pack (fun i j => F i j (pull h.coordinates q f))
  have hs : ∀ᵐ x ∂volume, ‖h.array F f x‖ ≤ lam⁻¹ * ‖(G ∘ h.coordinates.symm) x‖ :=
    (h.formula F f).mono fun _ he => (congrArg norm he).trans_le (h.sandwich_norm _)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hs _).trans ?_
  rw [norm_pull]
  refine (mul_le_mul_right (mul_le_mul_right (ht _) _) _).trans_eq ?_
  rw [pull_size]
  calc
    _ = (scale h.coordinates.symm q * scale h.coordinates q) *
        (ENNReal.ofReal lam⁻¹ * C * ‖f‖ₑ) := by ac_rfl
    _ = _ := by rw [scale_cancel,one_mul]

end Data
end Components
end Curvature.Elliptic.CZ.Frozen
