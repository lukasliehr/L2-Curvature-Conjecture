import Curvature.Analysis.CalderonZygmund.Frozen.Trace

/-!
# Recovering an ordered derivative from its trace and curl

Use the symbol on the original L² space for each term. The formula
applies to any weak derivative of a vector field on Euclidean space.
For a Hessian the antisymmetric correction vanishes.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

def Rows (v : Fin 3 → X → ℂ) (W : X → Hessian) : Prop :=
  ∀ i j, Sobolev.HasWeakDeriv volume ⊤ [axis i] (v j) (fun x => W x (i,j))

theorem transformed_rows {v : Fin 3 → X → ℂ} {W : X → Hessian}
    (hv : ∀ i, MemLp (v i) 2 volume) (hw : MemLp W 2 volume) (hd : Rows v W) :
    ∀ᵐ ξ ∂volume, ∀ i j, transformed W ξ (i,j) =
      (ξ i : ℂ) * ((2 * π * Complex.I) * hat (v j) ξ) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have hi := (Sobolev.weak_coordinate_fourier i (asTwo (v j))
    (asTwo (fun x => W x (i,j)))).mp ((hd i j).congr
      (ae_restrict_of_ae (asTwo_ae (hv j)).symm)
      (ae_restrict_of_ae (asTwo_ae (hw.eval_piLp (i,j))).symm))
  filter_upwards [hi] with ξ h
  change (𝓕 (asTwo (fun x => W x (i,j))) : L2) ξ = _
  rw [h,← Complex.coe_smul,smul_eq_mul,smul_eq_mul,hat]
  ring

namespace Data
variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

include h in
theorem symbol_rows (i j : Fin 3) (ξ : X) (W : Hessian) (v : Fin 3 → ℂ)
    (he : ∀ k l, W (k,l) = (ξ k : ℂ) * v l) :
    W (i,j) = (symbol A i j ξ : ℂ) * trace A W +
      ∑ k, (symbol A i k ξ : ℂ) * curl A k j W := by
  by_cases hx : ξ = 0
  · simp [he,hx]
  have hq : (quadratic A ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.quadratic_pos hx).ne'
  let Q := fun k l => ξ k * (A k l * ξ l)
  have hc : ∑ k, ∑ l, Q k l = quadratic A ξ := by
    simp only [quadratic,dotProduct,Matrix.mulVec,Finset.mul_sum,Q]
  symm
  calc
    _ = ∑ k, ∑ l, (Q k l : ℂ) * (W (i,j) / (quadratic A ξ : ℂ)) := by
      simp only [trace,curl,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [symbol,Q,Complex.ofReal_div,Complex.ofReal_mul,he]
      ring
    _ = _ := by
      simp_rw [← Finset.sum_mul,← Complex.ofReal_sum,hc]
      exact mul_div_cancel₀ _ hq

theorem divergence {v : Fin 3 → X → ℂ} {W : X → Hessian}
    (hv : ∀ i, MemLp (v i) 2 volume) (hw : MemLp W 2 volume) (hd : Rows v W)
    (i j : Fin 3) :
    (fun x => W x (i,j)) =ᵐ[volume] fun x =>
      h.action (fun y => trace A (W y)) x (i,j) +
        ∑ k, h.action (fun y => curl A k j (W y)) x (i,k) := by
  let a := fun x => trace A (W x)
  let b := fun k x => curl A k j (W x)
  let f := fun x => h.action a x (i,j)
  let g := fun k x => h.action (b k) x (i,k)
  let u := fun x => ∑ k, g k x
  have hf : MemLp f 2 volume := (h.action_two a (trace_mem _ hw)).1.eval_piLp _
  have hg (k) : MemLp (g k) 2 volume := (h.action_two (b k) (curl_mem _ k _ hw)).1.eval_piLp _
  have hu : MemLp u 2 volume := memLp_finsetSum _ fun k _ => hg k
  refine eq_of_hat (hw.eval_piLp (i,j)) (hf.add hu) ?_
  filter_upwards [transformed_rows hv hw hd,hat_add hf hu,hat_sum hg,h.hat_action i j a,
    ae_all_iff.mpr (fun k => h.hat_action i k (b k)),hat_trace A hw,
    ae_all_iff.mpr (fun k => hat_curl A k j hw)] with ξ hr h₁ h₂ h₃ h₄ h₅ h₆
  change Frozen.transformed W ξ (i,j) = hat (f+u) ξ
  rw [h₁]
  dsimp only [u,f,g] at *
  rw [h₂,h₃]
  simp only [h₄,a,b,h₅,h₆]
  exact h.symbol_rows i j ξ _ (fun j => (2 * π * Complex.I) * hat (v j) ξ) hr

theorem symmetric_rows {v : Fin 3 → X → ℂ} {W : X → Hessian}
    (hv : ∀ i, MemLp (v i) 2 volume) (hw : MemLp W 2 volume) (hd : Rows v W)
    (hs : ∀ x i j, W x (i,j) = W x (j,i)) :
    W =ᵐ[volume] h.action (fun x => trace A (W x)) := by
  have hz (k j) : (fun y => curl A k j (W y)) = 0 := by
    funext y
    exact Finset.sum_eq_zero fun l _ => by rw [hs y l j,sub_self,mul_zero]
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h.divergence hv hw hd i)),
    h.action_zero] with x he h0
  refine PiLp.ext fun k => ?_
  simpa only [hz,h0,Pi.zero_apply,PiLp.zero_apply,Finset.sum_const_zero,add_zero] using he k.1 k.2

end Data
end Curvature.Elliptic.CZ.Frozen
