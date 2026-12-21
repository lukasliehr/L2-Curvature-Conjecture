import Curvature.Heat.Setting.Real.Basic
import Curvature.Heat.ClosedForm.Gradient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Pointwise conjugation in the Hilbert and Lᵖ models

The scalar real structure induces one on Euclidean rows. The
same operation on measurable classes works at all exponents
including infinity. For L² it conjugates the integrated pairing.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate Topology
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Conjugation

def scalar : Conjugation ℂ where
  J := Complex.conjLIE.toLinearIsometry
  involutive z := by change conj (conj z) = z; simp
  inner z w := by
    change ⟪conj z,conj w⟫_ℂ = _
    simp [RCLike.inner_apply]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Conjugation H)

def rows (ι : Type*) [Fintype ι] : Conjugation (PiLp 2 fun _ : ι => H) where
  J := {
    toFun f := WithLp.toLp 2 fun i => C.J (f i)
    map_add' f g := PiLp.ext fun i => map_add C.J (f i) (g i)
    map_smul' a f := PiLp.ext fun i => map_smul C.J a (f i)
    norm_map' f := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun _ _ => congrArg (· ^ 2) (C.J.norm_map _) }
  involutive _ := PiLp.ext fun _ => C.involutive _
  inner f g := by
    rw [PiLp.inner_apply,PiLp.inner_apply,map_sum]
    exact Finset.sum_congr rfl fun _ _ => C.inner _ _

theorem rows_apply {ι : Type*} [Fintype ι] (f : PiLp 2 fun _ : ι => H) (i : ι) :
    (C.rows ι).J f i = C.J (f i) := rfl

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [Fact (1 ≤ p)]

def onLp (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp H p μ →ₗᵢ[ℝ] Lp H p μ where
  toLinearMap := (C.J.toContinuousLinearMap.compLpL p μ).toLinearMap
  norm_map' f := by
    change ‖C.J.toContinuousLinearMap.compLpL p μ f‖ = ‖f‖
    rw [Lp.norm_def,Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
    filter_upwards [C.J.toContinuousLinearMap.coeFn_compLpL f] with x hx
    rw [hx]
    exact C.J.norm_map _

theorem onLp_ae (f : Lp H p μ) : ⇑(C.onLp μ p f) =ᵐ[μ] fun x => C.J (f x) :=
  C.J.toContinuousLinearMap.coeFn_compLpL f

theorem onLp_apply (f : Lp H p μ) : C.onLp μ p (C.onLp μ p f) = f := by
  apply Lp.ext
  filter_upwards [C.onLp_ae (C.onLp μ p f),C.onLp_ae f] with x hx hu
  rw [hx,hu,C.apply_apply]

def fixedLp (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (Lp H p μ) where
  carrier := {u | C.onLp μ p u = u}
  zero_mem' := map_zero _
  add_mem' {_ _} hx hy := (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' r _ hx := (map_smul _ _ _).trans (congrArg (r • ·) hx)

theorem mem_fixedLp (f : Lp H p μ) :
    f ∈ C.fixedLp μ p ↔ ∀ᵐ x ∂μ, C.J (f x) = f x := by
  constructor
  · intro h
    have hh : C.onLp μ p f = f := h
    exact (C.onLp_ae f).symm.trans (.of_eq (congrArg (fun u : Lp H p μ => ⇑u) hh))
  · intro h
    exact Lp.ext ((C.onLp_ae f).trans h)

theorem closed_fixedLp (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (C.fixedLp μ p : Set (Lp H p μ)) :=
  isClosed_eq (C.onLp μ p).continuous continuous_id

def l2 (μ : Measure X) : Conjugation (Lp H 2 μ) where
  J := C.onLp μ 2
  involutive := C.onLp_apply
  inner f g := by
    rw [L2.inner_def,L2.inner_def,← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [C.onLp_ae f,C.onLp_ae g] with x hx hy
    exact (congrArg₂ (fun a b : H => ⟪a,b⟫_ℂ) hx hy).trans (C.inner _ _)

theorem fixed_l2 (μ : Measure X) : (C.l2 μ).fixed = C.fixedLp μ 2 := rfl

end Conjugation
end Curvature.Heat
