import Curvature.Measure.Coarea.ConnectionIdentities.Pairing

/-!
# The first derivative of the full contraction in a chart

For st:coarea:connection-identities, use an inverse frame moving by
minus the connection at the chosen point. The arrays themselves need
only one derivative there.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Coarea.Connection
open Tensor Chart Cap

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {x : E} {U : Set E}
    {G : E → Form E} {A B : E → Entries ι r s}

def Diff (A : E → Entries ι r s) (x : E) :=
  ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x

omit [Fintype ι] [DecidableEq ι] in
theorem Diff.curve (h : Diff A x) {c : ℝ → E} {v : E} (hc : HasDerivAt c v 0)
    (he : c 0 = x) : MatrixJet (A ∘ c) (A x) (partials A x v) := by
  refine ⟨by simp only [Function.comp_apply, he], fun i j => ?_⟩
  have H : DifferentiableAt ℝ (fun y => A y i j) (c 0) := he.symm ▸ h i j
  have hd := H.hasFDerivAt.comp_hasDerivAt 0 hc
  rw [he] at hd
  exact hd

variable [FiniteDimensional ℝ E]

def movedGram (b : Basis ι ℝ E) (G : E → Form E) (x v : E) (t : ℝ) :=
  let L := (motion (christoffel G x v) t).inverse
  Matrix.of fun i j => G (x + t • v) (L (b i)) (L (b j))

theorem gram_stationary (b : Basis ι ℝ E) (hg : IsMetricOn G U) (hx : x ∈ U) (v : E) :
    MatrixJet (movedGram b G x v) (gram (G x) b) 0 := by
  refine ⟨by ext i j; simp [movedGram,gram_apply], fun i j => ?_⟩
  let L := christoffel G x v
  have hv := ((hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt.hasLineDerivAt v
  have h (i) := (motion_inverse_deriv L).clm_apply (hasDerivAt_const (0 : ℝ) (b i))
  have hd := (hv.clm_apply (h i)).clm_apply (h j)
  simp only [motion_zero, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    zero_smul, add_zero, map_zero, L,
    hg.compatible hx, map_neg, neg_apply, add_apply] at hd
  convert! hd using 1
  simp only [Matrix.zero_apply]
  ring

def moving (b : Basis ι ℝ E) (G : E → Form E) (A : E → Entries ι r s) (x v : E) (t : ℝ) :=
  let L := motion (christoffel G x v) t
  Tensor.act (frameMatrix b L) (frameMatrix b L.inverse) (A (x + t • v))

theorem moving_jet (b : Basis ι ℝ E) (G : E → Form E) (hA : Diff A x) (v : E) :
    MatrixJet (moving b G A x v) (A x) (corrected b G A x v) := by
  let L := christoffel G x v
  have h₁ := frameMatrix_jet b (motion_deriv L) (motion_zero L)
  have h₂ := frameMatrix_jet b (motion_inverse_deriv L) (by simp)
  have en : frameMatrix b (-L) = -frameMatrix b L := map_neg (LinearMap.toMatrix b b) L.toLinearMap
  rw [en] at h₂
  have hc : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have H := ((h₁.power r).mul (hA.curve hc (by simp))).mul (h₂.power s)
  have hneg : powerDifferential s 1 (-frameMatrix b L) = -infinitesimal s (frameMatrix b L) :=
    infinitesimal_neg _ _
  simp only [powerMatrix_one, Matrix.one_mul, Matrix.mul_one, hneg, Matrix.mul_neg,
    ← sub_eq_add_neg] at H
  rw [add_comm _ (partials A x v)] at H
  exact H

theorem pair_diff (b : Basis ι ℝ E) (hg : IsMetricOn G U) (hx : x ∈ U)
    (hA : Diff A x) (hB : Diff B x) :
    DifferentiableAt ℝ (fun y => contractPair (gram (G y) b) (A y) (B y)) x := by
  have hd := hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)
  have he (i j) : ContDiffAt ℝ ∞ (fun y => gram (G y) b i j) x := by
    simp only [gram_apply]
    exact (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    ((hA i.1 i.2).mul (hB j.1 j.2)).mul
      (((contDiffAt_prod fun k _ => he (i.1 k) (j.1 k)).mul
        (contDiffAt_prod fun k _ => (hg.smooth_inverse_entry b (i.2 k) (j.2 k)).contDiffAt
          (hg.isOpen.mem_nhds hx))).differentiableAt (by simp))

theorem pair_deriv (b : Basis ι ℝ E) (hg : IsMetricOn G U) (hx : x ∈ U)
    (hA : Diff A x) (hB : Diff B x) (v : E) :
    fderiv ℝ (fun y => contractPair (gram (G y) b) (A y) (B y)) x v =
      contractPair (gram (G x) b) (corrected b G A x v) (B x) +
      contractPair (gram (G x) b) (A x) (corrected b G B x v) := by
  have hd := derivative_pair (gram_stationary b hg hx v)
    (gram_det_ne_zero (hg.invertible x hx) b) (moving_jet b G hA v) (moving_jet b G hB v)
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  refine ((pair_diff b hg hx hA hB).hasFDerivAt.hasLineDerivAt v).unique
    (hd.congr_of_eventuallyEq ?_)
  filter_upwards [motion_invertible (christoffel G x v),
    hc.continuousAt.eventually (hg.isOpen.eventually_mem
      (show x + (0:ℝ) • v ∈ U by simpa))] with t ht hu
  exact (move_pair b _ (hg.symm _ hu) (hg.invertible _ hu) _ _ _ ht).symm

end Curvature.Coarea.Connection
