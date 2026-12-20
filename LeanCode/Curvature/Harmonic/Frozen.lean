import Curvature.Harmonic.DifferenceFourier.Symbol
import Curvature.Harmonic.Integrability

/-!
# The constant-coefficient estimate at the centre of a harmonic chart

Step 2 of `sc:harmonic:ricci-flat-smooth`. The two weak derivatives give
one common complex multiplier times the two real coordinates. Summation
before taking norms preserves ellipticity.
-/

open Filter MeasureTheory FourierTransform Finset
open scoped ENNReal Real Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference
open Sobolev (L2Class Complexified embedL2)

variable {f : Scalar} {F : Fin 3 → Scalar} {H : Fin 3 → Fin 3 → Scalar}

/-- The principal part of one scalar equation, in the order of its weak jet. -/
def contract (A : X 3 → Mat 3) (H : Fin 3 → Fin 3 → Scalar) (x : X 3) : ℝ :=
  ∑ i, ∑ j, A x i j * H i j x

theorem Jet₂.contract_mem (w : Jet₂ f F H) (A : Mat 3) :
    MemLp (contract (fun _ => A) H) 2 volume :=
  memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (w.second i j).const_mul _

private theorem transform_sum {u : Fin 3 → Scalar}
    (hu : ∀ i, MemLp (u i) 2 volume) (hs : MemLp (fun x => ∑ i, u i x) 2 volume) :
    (scalarFourier hs : X 3 → Complexified ℝ) =ᵐ[volume]
      (fun ξ => ∑ i, scalarFourier (hu i) ξ) := by
  have he : hs.toLp _ = ∑ i, (hu i).toLp _ := by
    apply Lp.ext
    filter_upwards [hs.coeFn_toLp, Lp.coeFn_fun_finsetSum univ (fun i => (hu i).toLp _),
      ae_all_iff.mpr fun i => (hu i).coeFn_toLp] with x hx hx' hh
    exact hx.trans ((sum_congr rfl fun i _ => (hh i).symm).trans hx'.symm)
  change ⇑(Lp.fourierTransformₗᵢ (X 3) (Complexified ℝ) (embedL2 (hs.toLp _))) =ᵐ[volume] _
  rw [he, map_sum, map_sum]
  exact Lp.coeFn_fun_finsetSum _ _

private theorem transform_mul (hf : MemLp f 2 volume) (a : ℝ) :
    (scalarFourier (hf.const_mul a) : X 3 → Complexified ℝ) =ᵐ[volume]
      (fun ξ => a • scalarFourier hf ξ) := by
  change ⇑(𝓕 (embedL2 ((hf.const_smul a).toLp _)) : L2Class 3 (Complexified ℝ)) =ᵐ[volume] _
  have hs := MemLp.toLp_const_smul a hf
  let T := (Lp.fourierTransformₗᵢ (X 3) (Complexified ℝ)).toLinearEquiv.restrictScalars ℝ
  rw [hs, map_smul]
  change ⇑(T (a • embedL2 (hf.toLp _))) =ᵐ[volume] _
  rw [map_smul]
  exact Lp.coeFn_smul a _

private def common (hf : MemLp f 2 volume) (ξ : X 3) : Complexified ℝ :=
  ((Complex.I * ↑(2 * π)) ^ 2) • scalarFourier hf ξ

private theorem transform_hessian (w : Jet₂ f F H) (i j : Fin 3) :
    (scalarFourier (w.second i j) : X 3 → Complexified ℝ) =ᵐ[volume]
      (fun ξ => (ξ i * ξ j) • common w.mem ξ) := by
  filter_upwards [scalarFourier_deriv i (w.first j) (w.second i j) (w.weak₂ i j),
    scalarFourier_deriv j w.mem (w.first j) (w.weak₁ j)] with ξ hi hj
  rw [hi, hj, common, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  unfold derivSymbol
  push_cast
  ring

private theorem transform_contract (w : Jet₂ f F H) (A : Mat 3) :
    (scalarFourier (w.contract_mem A) : X 3 → Complexified ℝ) =ᵐ[volume]
      (fun ξ => (ξ.ofLp ⬝ᵥ A *ᵥ ξ.ofLp) • common w.mem ξ) := by
  let row : Fin 3 → Scalar := fun i x => ∑ j, A i j * H i j x
  have hm (i : Fin 3) : MemLp (row i) 2 volume :=
    memLp_finsetSum _ fun j _ => (w.second i j).const_mul _
  have hs (i : Fin 3) := transform_sum (u := fun j x => A i j * H i j x)
    (fun j => (w.second i j).const_mul _) (hm i)
  filter_upwards [transform_sum hm (w.contract_mem A), ae_all_iff.mpr hs,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => transform_mul (w.second i j) (A i j),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (transform_hessian w i)] with ξ he hs' hm' hh
  refine he.trans ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_smul]
  refine sum_congr rfl fun i _ => (hs' i).trans (sum_congr rfl fun j _ => (hm' i j).trans ?_)
  rw [hh]
  rw [smul_smul]
  congr 1
  ring

/-- The quadratic comparison for the inverse uses the same parameter. -/
theorem inverse_lower {Ω : Region₃} {Λ : ℝ} {g : X 3 → Mat 3}
    (hc : Comparable Ω Λ g) {x : X 3} (hx : x ∈ Ω) (v : X 3) :
    Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (g x)⁻¹ *ᵥ v.ofLp :=
  ((positive_matrix_bounds (hc.symmetric x hx) (inv_pos.mpr (zero_lt_one.trans_le hc.lower))
    ((inv_le_one_of_one_le₀ hc.lower).trans hc.lower) (hc.bounds x hx)).2.2 v).1

/-- The exact ordered square sum before replacing it by a sum of norms. -/
theorem Jet₂.frozen_sq (w : Jet₂ f F H) {A : Mat 3} {Λ : ℝ} (hΛ : 0 < Λ)
    (ha : ∀ v : X 3, Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp) :
    (∑ i, ∑ j, (eLpNorm (H i j) 2 volume).toReal ^ 2) ≤
      (Λ * (eLpNorm (contract (fun _ => A) H) 2 volume).toReal) ^ 2 := by
  have hi {u : Scalar} (hu : MemLp u 2 volume) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (scalarFourier hu))).mp
      (Lp.memLp _)
  have he {u : Scalar} (hu : MemLp u 2 volume) :
      (eLpNorm u 2 volume).toReal ^ 2 = ∫ ξ, ‖scalarFourier hu ξ‖ ^ 2 := by
    rw [← norm_scalarFourier hu, Sobolev.l2_norm_sq]
  have hi' (i : Fin 3) := integrable_finsetSum univ fun j _ => hi (w.second i j)
  rw [mul_pow, he (w.contract_mem A), ← integral_const_mul]
  simp_rw [fun i j => he (w.second i j)]
  simp_rw [← integral_finsetSum univ (fun j _ => hi (w.second _ j))]
  rw [← integral_finsetSum univ (fun i _ => hi' i)]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hi' i))
    ((hi (w.contract_mem A)).const_mul _)
  filter_upwards [transform_contract w A,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (transform_hessian w i)] with ξ hc hh
  have h := (inv_mul_le_iff₀ hΛ).mp (ha ξ)
  simp only [hc, hh, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul,
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, ← sq, ← mul_assoc]
  rw [← mul_pow Λ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h 2) (sq_nonneg _)

/-- A convenient sum of component norms costs a factor of three. -/
theorem Jet₂.frozen (w : Jet₂ f F H) {A : Mat 3} {Λ : ℝ} (hΛ : 0 < Λ)
    (ha : ∀ v : X 3, Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp) :
    secondSize H ≤ 3 * (Λ * (eLpNorm (contract (fun _ => A) H) 2 volume).toReal) := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3 × Fin 3))
    (fun _ => (1:ℝ)) (fun p => (eLpNorm (H p.1 p.2) 2 volume).toReal)
  simp only [Fintype.sum_prod_type, one_pow, one_mul, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul] at he
  rw [mul_pow]
  apply he.trans
  norm_num
  exact w.frozen_sq hΛ ha

end Curvature.RicciCoordinates.Difference
