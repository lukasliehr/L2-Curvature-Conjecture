import Curvature.Geometry.Bochner.Norm
import Curvature.Introduction.Maximal.Constraints
import Curvature.Einstein.NormalFlow.Field

/-!
# Pointwise tensor bounds in a transported basis

In `st:fd203-3:forms` the inverse entries and the entries of
the second form bound the 81 terms in the contraction. A second
calculation in an orthonormal basis gives the directional estimate
from that same contraction, without changing its constant.
-/

open Filter Module Set Matrix
open scoped ENNReal ContDiff Topology Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Forms
open Weighted (X)
open Sobolev (axis)
open Einstein (metric point spacePart spacetime spatial Sym Mat)
open Einstein.CanonicalData (sliceIn)
open Einstein.NormalFlow (lapse gradient normal)

def B (L : ℝ) := L + L^3
def K₀ (L J : ℝ) := 6*L^2*J
def K₂ (L J : ℝ) := 9*B L*K₀ L J
def C₂ (L J : ℝ) := 2*L*K₂ L J

theorem K₂_pos {L J : ℝ} (hL : 0 < L) (hJ : 0 < J) : 0 < K₂ L J := by
  unfold K₂ B K₀
  positivity

theorem C₂_pos {L J : ℝ} (hL : 0 < L) (hJ : 0 < J) : 0 < C₂ L J :=
  mul_pos (mul_pos (by norm_num) hL) (K₂_pos hL hJ)

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {H : E ≃ₗ[ℝ] Dual ℝ E} (K : LinearMap.BilinForm ℝ E)
    (b : Basis (Fin 3) ℝ E)
open Tensor

theorem length_coordinates (hs : ∀ u v, H u v = H v u) :
    metricNorm H (ofBilinear K) =
      let A := (Matrix.of fun i j => H (b i) (b j))⁻¹
      √(∑ i, ∑ j, ∑ a, ∑ c, A i a * A j c * K (b i) (b j) * K (b a) (b c)) := by
  rw [metricNorm,metricPair_components b _ hs]
  simp only [Bochner.sum_rank_two, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty,
    one_mul,Fin.prod_univ_two,components_eq_evaluate,ofBilinear_apply]
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem length_le {L J : ℝ} (hL : 0 < L) (hJ : 0 < J) (hs : ∀ u v, H u v = H v u)
    (ha : ∀ i j, |(Matrix.of fun i j => H (b i) (b j))⁻¹ i j| ≤ B L)
    (hk : ∀ i j, |K (b i) (b j)| ≤ K₀ L J) :
    metricNorm H (ofBilinear K) ≤ K₂ L J := by
  rw [length_coordinates K b hs,Real.sqrt_le_iff]
  refine ⟨(K₂_pos hL hJ).le,?_⟩
  have hb : 0 ≤ B L := by unfold B; positivity
  have hc : 0 ≤ K₀ L J := by unfold K₀; positivity
  let A := (Matrix.of fun i j => H (b i) (b j))⁻¹
  have he (i j a c) :
      A i a * A j c * K (b i) (b j) * K (b a) (b c) ≤ B L * B L * K₀ L J * K₀ L J := by
    refine (le_abs_self _).trans ?_
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (ha i a) (ha j c) (abs_nonneg _) hb)
      (hk i j) (abs_nonneg _) (by positivity)) (hk a c) (abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => he i j a c).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,K₂]
  exact le_of_eq (by ring)

theorem diagonal (hb : Observer.OrthoFrame H.toLinearMap b) (v : E) :
    |K v v| ≤ metricNorm H (ofBilinear K) * H v v := by
  let a := fun p : Fin 3 × Fin 3 => K (b p.1) (b p.2)
  let d := fun p : Fin 3 × Fin 3 => b.repr v p.1 * b.repr v p.2
  have he : K v v = ∑ p, a p * d p := by
    rw [Fintype.sum_prod_type]
    calc
      _ = K (∑ i, b.repr v i • b i) (∑ j, b.repr v j • b j) := by rw [b.sum_repr]
      _ = _ := by
        simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,a,d,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hs : H v v = ∑ i, (b.repr v i)^2 := hb.squared v
  have hd : (∑ p, d p ^ 2) = (H v v)^2 := by
    rw [Fintype.sum_prod_type,hs,sq]
    simp only [d,mul_pow,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  have hk : metricNorm H (ofBilinear K) = √(∑ p, a p ^ 2) := by
    rw [metricNorm,metricPair_ortho (b := b) (L := H) (fun i j => hb i j),
      Bochner.sum_rank_two,Fintype.sum_prod_type]
    simp only [components_eq_evaluate,ofBilinear_apply,sq]
    rfl
  have hv : 0 ≤ H v v := by rw [hs]; positivity
  rw [he,hk]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),← hd]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ a d

end
end Curvature.WaveAtlas.Forms
