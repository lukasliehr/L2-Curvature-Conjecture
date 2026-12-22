import Curvature.Initial.MetricCoefficients.Basic

/-!
# Complex covariant contractions

For `st:fm091-1:metric-coefficients`, the second tensor has two
ordered slots. Factor the inner slot using the positive matrix square
root, then apply the sharp one-slot estimate in the outer slot.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.MetricCoefficients
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open RicciCoordinates (Mat form)
open Sobolev (classicalGradient Gradient)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} (hg : Inversion.Metric g) (hη : η g ≤ 1/2)

open scoped ComplexConjugate

def pair (M : Mat 3) (v w : One) : ℂ :=
  ∑ i, ∑ j, (M i j : ℂ) * (v i * conj (w j))

def pair₂ (M : Mat 3) (T : Two) : ℂ :=
  ∑ i, ∑ j, (M i j : ℂ) * pair M (T i) (T j)

theorem pair₂_apply (M : Mat 3) (T : Two) :
    pair₂ M T = ∑ i, ∑ k, ∑ j, ∑ l, (M i k : ℂ) * M j l * (T i j * conj (T k l)) := by
  simp only [pair₂,pair,Finset.mul_sum,mul_assoc]

private def read (S : Mat 3) (v : One) (i : Fin 3) : ℂ :=
  ∑ j, (S i j : ℂ) * v j

private def column (S : Mat 3) (T : Two) (i : Fin 3) : One :=
  WithLp.toLp 2 fun j => read S (T j) i

private theorem factor (S : Mat 3) (v w : One) :
    pair (Sᵀ*S) v w = ∑ l, read S v l * conj (read S w l) := by
  simp only [pair,read,Matrix.mul_apply,Matrix.transpose_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem factor_real (S : Mat 3) (v : One) :
    (pair (Sᵀ*S) v v).re = ∑ l, ‖read S v l‖^2 := by
  rw [factor]
  simp only [Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem factor₂ (S : Mat 3) (T : Two) :
    pair₂ (Sᵀ*S) T = ∑ l, pair (Sᵀ*S) (column S T l) (column S T l) := by
  conv_lhs => simp only [pair₂,factor S,Finset.mul_sum]
  conv_rhs =>
    simp only [pair,column]
    rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem column_norm (S : Mat 3) (T : Two) :
    ∑ l, ‖column S T l‖^2 = ∑ i, (pair (Sᵀ*S) (T i) (T i)).re := by
  simp only [factor_real,Sobolev.gradient_norm_sq,column]
  rw [Finset.sum_comm]

theorem real_pair {M : Mat 3} (hm : M.PosDef) (v : One) :
    ((pair M v v).re:ℂ) = pair M v v := by
  obtain ⟨S,⟨hs,he⟩,_⟩ := MatrixBounds.square_root hm
  have hh : Sᵀ*S = M := by rw [(Matrix.isHermitian_iff_isSymm.mp hs.isHermitian).eq,← sq,he]
  rw [← hh,factor]
  simp only [Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.ofReal_sum]

theorem real_pair₂ {M : Mat 3} (hm : M.PosDef) (T : Two) :
    ((pair₂ M T).re:ℂ) = pair₂ M T := by
  obtain ⟨S,⟨hs,he⟩,_⟩ := MatrixBounds.square_root hm
  have hh : Sᵀ*S = M := by rw [(Matrix.isHermitian_iff_isSymm.mp hs.isHermitian).eq,← sq,he]
  rw [← hh,factor₂,Complex.re_sum,Complex.ofReal_sum,hh]
  exact Finset.sum_congr rfl fun _ _ => real_pair hm _

include hg hη

theorem one_bounds (x : X) (v : One) :
    1/2 * ‖v‖^2 ≤ (pair (G g x) v v).re ∧
    (pair (G g x) v v).re ≤ 3/2 * ‖v‖^2 := by
  let r : X := WithLp.toLp 2 fun i => (v i).re
  let t : X := WithLp.toLp 2 fun i => (v i).im
  have hn : ‖v‖^2 = ‖r‖^2 + ‖t‖^2 := by
    rw [Sobolev.gradient_norm_sq,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [r,t,sq]
  have he : (pair (G g x) v v).re = form (G g x) r r + form (G g x) t t := by
    simp only [pair,Complex.re_sum,RicciCoordinates.form_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [r,t,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im]
    ring
  rw [hn,he,mul_add,mul_add]
  have hr := inverse_bounds hg hη x r
  have ht := inverse_bounds hg hη x t
  exact ⟨add_le_add hr.1 ht.1,add_le_add hr.2 ht.2⟩

theorem two_bounds (x : X) (T : Two) :
    (1/2:ℝ)^2 * ‖T‖^2 ≤ (pair₂ (G g x) T).re ∧
    (pair₂ (G g x) T).re ≤ (3/2:ℝ)^2 * ‖T‖^2 := by
  obtain ⟨S,⟨hs,he⟩,_⟩ := MatrixBounds.square_root (hg.inverse.positive x)
  have hh : Sᵀ*S = G g x := by rw [(Matrix.isHermitian_iff_isSymm.mp hs.isHermitian).eq,← sq,he]
  have hx (U : Two) :
      1/2 * ‖U‖^2 ≤ ∑ i, (pair (G g x) (U i) (U i)).re ∧
      (∑ i, (pair (G g x) (U i) (U i)).re) ≤ 3/2 * ‖U‖^2 := by
    rw [Sobolev.gradient_norm_sq,Finset.mul_sum,Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun _ _ => (one_bounds hg hη x _).1,
      Finset.sum_le_sum fun _ _ => (one_bounds hg hη x _).2⟩
  let U : Two := WithLp.toLp 2 (column S T)
  have hu : ‖U‖^2 = ∑ i, (pair (G g x) (T i) (T i)).re := by
    rw [Sobolev.gradient_norm_sq,← hh]
    exact column_norm S T
  have hb := hx U
  rw [hu] at hb
  rw [← hh,factor₂,Complex.re_sum,hh]
  change (1/2:ℝ)^2 * ‖T‖^2 ≤ ∑ i, (pair (G g x) (U i) (U i)).re ∧
    (∑ i, (pair (G g x) (U i) (U i)).re) ≤ (3/2:ℝ)^2 * ‖T‖^2
  constructor <;> linarith only [hb.1,hb.2,(hx T).1,(hx T).2]

end Curvature.Initial.MetricCoefficients
