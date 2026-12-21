import Curvature.DivCurl.Recovery.Commute.Constraints
import Curvature.DivCurl.Recovery.Commute.Input

/-!
# Pointwise divergence and curl bounds

Step 2 of `st:a21-intrinsic-recovery:bounds`. Move the outer derivative
through the ordered list, use the differentiated constraints, and sum
the three trace errors or the two alternating errors. One scalar bounds
all components, independently of the chosen spatial orthonormal basis.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Commute
open Tensor
open Harmonic (X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o) {p : M}

def rhs (n : ℕ) (p : M) : ℝ :=
  length h.spatial (h.U_regular Initial.basis 0 {3}) (n+1) p +
    3 * cost n * error h.spatial (h.k_smooth Initial.basis) n p

theorem rhs_nonneg (n : ℕ) (p : M) : 0 ≤ rhs h n p :=
  add_nonneg (length_nonneg _ _ _ _)
    (mul_nonneg (mul_nonneg (by norm_num) (cost_nonneg _)) (error_nonneg _ _ _ _))

theorem bounds (n : ℕ) (e : Frame h.spatial p) (I : Fin (2+n) → Spatial) :
    |Current.D (input (n+1)) e.val
      (covariantDerivative Initial.basis h.spatial.toSmoothMetric
        (h.spatial.covJets (h.k_smooth Initial.basis).coarea (n+1)) p) I| ≤ rhs h n p ∧
    ∀ a b, |Current.H (input (n+1)) e.val
      (covariantDerivative Initial.basis h.spatial.toSmoothMetric
        (h.spatial.covJets (h.k_smooth Initial.basis).coarea (n+1)) p) a b I| ≤ rhs h n p := by
  obtain ⟨L,l,hL,hP⟩ := input_components h.spatial (h.k_smooth Initial.basis) n I e
  let V (a b) := jet h.spatial (h.k_smooth Initial.basis) ![b,l] (a::L) ⟨p,e.val⟩
  let U (a b) := jet h.spatial (h.k_smooth Initial.basis) ![b,l] (L ++ [a]) ⟨p,e.val⟩
  let C := cost n * error h.spatial (h.k_smooth Initial.basis) n p
  have hc : 0 ≤ C := mul_nonneg (cost_nonneg _) (error_nonneg _ _ _ _)
  have he (a b : Spatial) : |V a b - U a b| ≤ C :=
    input_bound h.spatial (h.k_smooth Initial.basis) L hL a b l e
  simp only [Current.D,Current.H,hP,rhs,mul_assoc]
  constructor
  · have hm : ∑ a, U a a = 0 := momentum h L e l
    change |∑ a, V a a| ≤ _ + 3 * C
    rw [← sub_zero (∑ a, V a a),← hm,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun a _ => he a a)).trans ?_)
    simpa [Spatial] using le_add_of_nonneg_left (a := 3 * C)
      (length_nonneg h.spatial (h.U_regular Initial.basis 0 {3}) p (n+1))
  · intro a b
    have hu : |U a b - U b a| ≤ length h.spatial (h.U_regular Initial.basis 0 {3}) (n+1) p := by
      unfold U
      rw [codazzi,abs_neg,← hL]
      exact abs_jet_le _ _ _ _ _
    change |V a b - V b a| ≤ _ + 3 * C
    have hv := (abs_sub_le (V a b) (U a b) (V b a)).trans
      (add_le_add (he a b) ((abs_sub_le (U a b) (U b a) (V b a)).trans
        (add_le_add hu ((abs_sub_comm _ _).le.trans (he b a)))))
    linarith only [hv,hc]

end Curvature.DivCurl.Recovery.Commute
