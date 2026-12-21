import Curvature.Graph.SpatialFlow.Coefficients

/-!
# Operator norm estimates for spatial derivatives

For Lemma 28.22 the derivative of R contains no term proportional to
R itself. The operator bound uses the first and second metric jets only,
with the differential bounds of U taken on a fixed compact region.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.SpatialFlow

open Harmonic (X)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Einstein (point spacetime)
open FirstJets (U)
open Einstein (Sym canonicalSet)

def velocityCost (Λ : ℝ) :=
  max 0 (sSup ((fun g => ‖fderiv ℝ U g‖ + ‖fderiv ℝ (fderiv ℝ U) g‖) ''
    canonicalSet (2*Λ)))

theorem velocityCost_nonneg (Λ : ℝ) : 0 ≤ velocityCost Λ := le_max_left _ _

theorem velocity_bounds {Λ : ℝ} (hΛ : 1 ≤ Λ) {g : Sym 4} (hg : g ∈ canonicalSet (2*Λ)) :
    ‖fderiv ℝ U g‖ ≤ velocityCost Λ ∧
    ‖fderiv ℝ (fderiv ℝ U) g‖ ≤ velocityCost Λ := by
  let f := fun y => ‖fderiv ℝ U y‖ + ‖fderiv ℝ (fderiv ℝ U) y‖
  have hc : ContinuousOn f (canonicalSet (2*Λ)) :=
    (dU_smooth.continuousOn.norm.add d₂U_smooth.continuousOn.norm).mono
      (Einstein.canonicalSet_admissible (by linarith))
  have hb : f g ≤ velocityCost Λ :=
    (le_csSup ((Einstein.canonicalSet_compact (2*Λ)).image_of_continuousOn hc).bddAbove
      (mem_image_of_mem f hg)).trans (le_max_right _ _)
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hb,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hb⟩

private theorem point_norm (v : X) : ‖point 0 v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  simp

private theorem bilinear_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] E →L[ℝ] F) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ v w, ‖A v w‖ ≤ C * ‖v‖ * ‖w‖) : ‖A‖ ≤ C :=
  A.opNorm_le_bound hc fun v => (A v).opNorm_le_bound
    (mul_nonneg hc (norm_nonneg _)) (h v)

private theorem composition_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : EndX) (k : X → E) (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F)
    (DU : F →L[ℝ] X) (D₂U : F →L[ℝ] F →L[ℝ] X) (H₁ H₂ : Hessian)
    {C d : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ d)
    (hi : ‖p‖ ≤ C) (hk : ∀ v, ‖k v‖ ≤ C * ‖v‖) (h₁ : ‖DU‖ ≤ d) (h₂ : ‖D₂U‖ ≤ d)
    (hl : ∀ v w, H₁ v w = p (DU (B (k v) (k w))))
    (hq : ∀ v w, H₂ v w = p (D₂U (A (k v)) (A (k w)))) :
    ‖H₁ + H₂‖ ≤ C ^ 3 * d * (‖B‖ + ‖A‖^2) := by
  rw [mul_add]
  refine (norm_add_le H₁ H₂).trans (add_le_add
    (bilinear_bound H₁ (C := C ^ 3 * d * ‖B‖) (by positivity) ?_)
    (bilinear_bound H₂ (C := C ^ 3 * d * ‖A‖^2) (by positivity) ?_))
  · intro v w
    rw [hl]
    have hb := B.le_of_opNorm₂_le_of_le le_rfl (hk v) (hk w)
    exact (p.le_of_opNorm_le hi (DU (B (k v) (k w)))).trans
      ((mul_le_mul_of_nonneg_left ((DU.le_of_opNorm_le h₁ (B (k v) (k w))).trans
        (mul_le_mul_of_nonneg_left hb hd)) hc).trans_eq (by ring))
  · intro v w
    rw [hq]
    have ha (u : X) : ‖A (k u)‖ ≤ ‖A‖ * (C * ‖u‖) :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hk u) (norm_nonneg A))
    have hb := D₂U.le_of_opNorm₂_le_of_le h₂ (ha v) (ha w)
    exact (p.le_of_opNorm_le hi (D₂U (A (k v)) (A (k w)))).trans
      ((mul_le_mul_of_nonneg_left hb hc).trans_eq (by ring))

theorem coefficient_bound (c : Input) (A : DG) (B : DDG) {C d : ℝ} (hc : 0 ≤ C)
    (hd : 0 ≤ d)
    (hp : ‖c.2‖ ≤ C) (hi : ‖c.2.inverse‖ ≤ C)
    (h₁ : ‖fderiv ℝ U c.1‖ ≤ d)
    (h₂ : ‖fderiv ℝ (fderiv ℝ U) c.1‖ ≤ d) :
    ‖Rlinear c B + Rquadratic c A A‖ ≤ C ^ 3 * d * (‖B‖ + ‖A‖^2) := by
  have h (v : X) : ‖point 0 (c.2 v)‖ ≤ C * ‖v‖ := by
    rw [point_norm]
    exact c.2.le_of_opNorm_le hp _
  exact composition_bound (E := Einstein.X) (F := Sym 4) c.2.inverse
    (fun v => point 0 (c.2 v)) A B (fderiv ℝ U c.1) (fderiv ℝ (fderiv ℝ U) c.1)
    (Rlinear c B) (Rquadratic c A A) hc hd hi h h₁ h₂ (Rlinear_apply c B)
    (Rquadratic_apply c A A)

end Curvature.Graph.SpatialFlow
