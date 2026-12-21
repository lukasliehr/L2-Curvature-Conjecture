import Curvature.Einstein.State.Energy.Classes
import Curvature.Einstein.EuclideanNorms.Embedding

/-!
# Uniform coefficient-derivative estimates

For `st:fd029-1:normalized-energy`, each first partial of G is one
row of V. The operator derivatives are controlled on the compact
coefficient region, and a single H² bound on V controls all rows
pointwise by Euclidean Sobolev embedding.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class indices)
open Reduction (E Op State)

namespace Energy

def differentialBound (L : Region) (A : E → Op) :=
  max 0 (sSup ((fun z => ‖fderiv ℝ A z‖) '' Reduction.region L))

def partialCost (L : Region) (M : ℝ) (A : E → Op) (i : Fin 4) :=
  differentialBound L A * (‖Reduction.row i‖ * (Weighted.C₂.toReal * max M 0))

def cost (L : Region) (M : ℝ) : ℝ :=
  (1/2:ℝ) * (partialCost L M Reduction.A₀ 0 +
    ∑ j : Fin 3, partialCost L M (fun z => Reduction.A z j) j.succ)

theorem partialCost_nonneg (L : Region) (M : ℝ) (A : E → Op) (i : Fin 4) :
    0 ≤ partialCost L M A i := by
  unfold partialCost differentialBound
  positivity

theorem cost_nonneg (L : Region) (M : ℝ) : 0 ≤ cost L M :=
  mul_nonneg (by norm_num) (add_nonneg (partialCost_nonneg _ _ _ _)
    (Finset.sum_nonneg fun _ _ => partialCost_nonneg _ _ _ _))

theorem differential_le (L : Region) {A : E → Op} (hA : ContDiffOn ℝ ∞ A Reduction.domain)
    {z : E} (hz : z ∈ Reduction.region L) : ‖fderiv ℝ A z‖ ≤ differentialBound L A := by
  have hc := (hA.continuousOn_fderiv_of_isOpen Reduction.domain_open (by simp)).mono
    (Reduction.region_subset L)
  obtain ⟨C,hC⟩ := (Reduction.region_compact L).exists_bound_of_continuousOn (f := fderiv ℝ A) hc
  have hb : BddAbove ((fun y => ‖fderiv ℝ A y‖) '' Reduction.region L) :=
    ⟨C,by rintro _ ⟨y,hy,rfl⟩; exact hC y hy⟩
  exact (le_csSup hb (mem_image_of_mem _ hz)).trans (le_max_right _ _)

variable {T t σ : ℝ}

theorem maps (hσ : σ = -1 ∨ σ = 1) :
    MapsTo (fun s => σ * s) (Icc 0 T) (Icc (-T) T) := by
  rintro s ⟨hl,hu⟩
  rcases hσ with rfl|rfl <;> constructor <;> linarith

theorem abs_sign (hσ : σ = -1 ∨ σ = 1) : |σ| = 1 := by
  rcases hσ with rfl|rfl <;> norm_num

theorem norm_sign {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hσ : σ = -1 ∨ σ = 1) (w : W) : ‖σ • w‖ = ‖w‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_sign hσ,one_mul]

theorem signed_derivative {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → W} {v : W} (hσ : σ = -1 ∨ σ = 1)
    (hd : HasDerivWithinAt f v (Icc (-T) T) (σ*t)) :
    HasDerivWithinAt (fun s => f (σ*s)) (σ • v) (Icc 0 T) t := by
  have hs : HasDerivAt (fun s => σ*s) σ t := by
    simpa using (hasDerivAt_id' t).const_mul σ
  exact hd.scomp t hs.hasDerivWithinAt (maps hσ)

variable {K L : Region} {G : Field E} {V : Field State} {M : ℝ}
    (h : SmoothPath K L T G V) (hV : ∀ τ ∈ Icc (-T) T, size 2 (V τ) ≤ M)

include h hV

theorem state_bound (ht : t ∈ Icc (-T) T) (x : Domain) :
    ‖V t x‖ ≤ Weighted.C₂.toReal * max M 0 := by
  obtain ⟨w,_,he⟩ := h.smooth.boundedValue
  have hn := (h.smooth.memSobolev 2 ht).bounded_norm
    (u := w t) (EventuallyEq.of_eq (he t ht))
  rw [← congrFun (he t ht) x]
  exact ((w t).norm_coe_le_norm x).trans
    (hn.trans (mul_le_mul_of_nonneg_left ((hV t ht).trans (le_max_left _ _)) ENNReal.toReal_nonneg))

theorem partial_bound {A : E → Op} (hA : ContDiffOn ℝ ∞ A Reduction.domain)
    (i : Fin 4) (ht : t ∈ Icc (-T) T) (x : Domain) :
    ‖fderiv ℝ A (G t x) (Reduction.row i (V t x))‖ ≤ partialCost L M A i := by
  apply (fderiv ℝ A (G t x)).le_of_opNorm_le (differential_le L hA (h.values _ ht x)) _ |>.trans
  exact mul_le_mul_of_nonneg_left (((Reduction.row i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (state_bound h hV ht x) (norm_nonneg (Reduction.row i)))) (le_max_left _ _)

end Energy
end Curvature.Einstein.Iteration
