import Curvature.Measure.Coarea.ConnectionIdentities.Gradient
import Curvature.Measure.Coarea.ConnectionIdentities.Real

/-!
# Connection identities including the faces

Lemma 30.7 (st:coarea:connection-identities). The divergence formula is
Coarea.boundary_divergence. The Hessian calculation in symmetric_gradient
and the following compatibility law act on all ambient directions.
For complex sections the pairing is linear in the first entry.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.Connection
open Tensor Cap

variable {E M H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {p : M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem complex_rule {u : M → ℂ}
    (hr : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => (u q).re) p)
    (hi : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => (u q).im) p)
    (v : TangentSpace I p) :
    mvfderiv I u p v = ⟨mvfderiv I (fun q => (u q).re) p v,
      mvfderiv I (fun q => (u q).im) p v⟩ := by
  have hd : MDifferentiableAt I 𝓘(ℝ,ℂ) u p := by
    have H := Complex.equivRealProdCLM.symm.toContinuousLinearMap.differentiableAt.mdifferentiableAt
      |>.comp p (hr.prodMk_space hi)
    exact H
  have H (L : ℂ →L[ℝ] ℝ) :
      mvfderiv I (L ∘ u) p v = L (mvfderiv I u p v) := by
    rw [mvfderiv, mfderiv_comp _ L.differentiableAt.mdifferentiableAt hd,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  exact Complex.ext (H Complex.reCLM).symm (H Complex.imCLM).symm

/-- The extension is taken componentwise, with the same base point and
direction for both real tensors. -/
def complexCov (b : Basis ι ℝ E) (F : Ambient I M r s × Ambient I M r s)
    (p : M) (v : TangentSpace I p) : ComplexTensor (TangentSpace I p) r s :=
  (cov ha hg b F.1 p v, cov ha hg b F.2 p v)

def C1 (I : ModelWithCorners ℝ E H) (b : Basis ι ℝ E)
    (F : Ambient I M r s × Ambient I M r s) : Prop :=
  RegularTensor I b 1 F.1 ∧ RegularTensor I b 1 F.2

theorem hermitian_derivative {b : Basis ι ℝ E} {F G : Ambient I M r s × Ambient I M r s}
    (hF : C1 I b F) (hG : C1 I b G) (p : M) (v : TangentSpace I p) :
    mvfderiv I (fun q => complexMetricPair (hg.flat q) (F.1 q,F.2 q) (G.1 q,G.2 q)) p v =
      complexMetricPair (hg.flat p) (complexCov ha hg b F p v) (G.1 p,G.2 p) +
      complexMetricPair (hg.flat p) (F.1 p,F.2 p) (complexCov ha hg b G p v) := by
  have h₁ := pairing_jet ha hg hF.1 hG.1 p
  have h₂ := pairing_jet ha hg hF.2 hG.2 p
  have h₃ := pairing_jet ha hg hF.2 hG.1 p
  have h₄ := pairing_jet ha hg hF.1 hG.2 p
  rw [complex_rule (h₁.1.add h₂.1) (h₃.1.sub h₄.1)]
  apply Complex.ext
  · simp only [complexMetricPair, complexCov, Complex.add_re, mvfderiv_fun_add h₁.1 h₂.1,
      add_apply, h₁.2 v, h₂.2 v]
    abel
  · simp only [complexMetricPair, complexCov, Complex.add_im, mvfderiv_fun_sub h₃.1 h₄.1,
      sub_apply, h₃.2 v, h₄.2 v]
    abel

end Curvature.Coarea.Connection
