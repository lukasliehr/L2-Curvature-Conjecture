import Curvature.Weighted.Elliptic.GraphRecovery.Collar
import Curvature.Weighted.Elliptic.Low.Classical
import Curvature.Weighted.Elliptic.Recovery.Coefficient
import Curvature.Weighted.Elliptic.Connection.Matrix

/-!
# Metric gradients on compact transition patches

The change of chart in `st:fm016-3:graph-recovery` involves only
the values and first derivatives of the transition Jacobian and
of the comparison chart metric. The compact sets used to bound
the Jacobian derivative are independent of the metric.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.MetricChange (jac changed)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Extension.Ball.Density (norm_apply_le_first continuousAt_D₁)
open Harmonic.MetricChange (smooth_jac matrixOf_bound fderiv_transpose)
open Curvature.Elliptic.CZ (spectral_size mem_Sym_iff)

namespace GraphRecovery

def transferCost (Λ B K : ℝ) :=
  3 * ((K * (3*Λ) + (3*Λ) * (B * Λ)) * (3*Λ) + (3*Λ) * (3*Λ) * K)

private theorem prod_le {A B : Mat 3} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a*b :=
  (Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem transfer {Y : X → X} {G : X → Mat 3} {x : X} {Λ B K : ℝ}
    (hy : ContDiffAt ℝ ∞ Y x) (hj : ContDiffAt ℝ ∞ (jac Y) x)
    (hg : ContDiffAt ℝ ∞ G (Y x)) (hΛ : ‖fderiv ℝ Y x‖ ≤ Λ)
    (hK : ‖D₁ (jac Y) x‖ ≤ K) (hG : ‖G (Y x)‖ ≤ 3*Λ) (hB : ‖D₁ G (Y x)‖ ≤ B) :
    ‖D₁ (changed G Y) x‖ ≤ transferCost Λ B K := by
  let J := jac Y
  let F := G ∘ Y
  have hc : ContDiffAt ℝ ∞ F x := hg.comp x hy
  have ht : ContDiffAt ℝ ∞ (fun z => (J z)ᵀ) x :=
    Harmonic.MetricChange.transpose.contDiff.contDiffAt.comp x hj
  have hJ : ‖J x‖ ≤ 3*Λ := matrixOf_bound hΛ
  have hJ' : ‖(J x)ᵀ‖ ≤ 3*Λ := by rw [frobenius_transpose]; exact hJ
  let C := (K * (3*Λ) + (3*Λ) * (B * Λ)) * (3*Λ) + (3*Λ) * (3*Λ) * K
  have hpart (i : Fin 3) : ‖D₁ (changed G Y) x i‖ ≤ C := by
    let v := Sobolev.axis i
    have hv : ‖v‖ = 1 := Sobolev.norm_axis _
    have h₁ : ‖fderiv ℝ J x v‖ ≤ K := by
      exact (norm_apply_le_first _ _).trans (by rw [hv,mul_one]; exact hK)
    have h₂ : ‖fderiv ℝ (fun z => (J z)ᵀ) x v‖ ≤ K := by
      rw [fderiv_transpose hj,frobenius_transpose]
      exact h₁
    have h₃ : ‖fderiv ℝ F x v‖ ≤ B * Λ := by
      erw [show F = G ∘ Y from rfl, fderiv_comp _ (hg.differentiableAt (by simp))
        (hy.differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
      exact (norm_apply_le_first _ _).trans (mul_le_mul hB
        (by simpa only [hv,mul_one] using (fderiv ℝ Y x).le_of_opNorm_le hΛ v)
        (norm_nonneg _) ((norm_nonneg _).trans hB))
    change ‖fderiv ℝ (fun z => (J z)ᵀ * F z * J z) x v‖ ≤ C
    erw [Harmonic.MetricChange.fderiv_mul (ht.mul hc) hj,
      Harmonic.MetricChange.fderiv_mul ht hc]
    exact (norm_add_le _ _).trans (add_le_add
      (prod_le ((norm_add_le _ _).trans (add_le_add (prod_le h₂ hG) (prod_le hJ' h₃))) hJ)
      (prod_le (prod_le hJ' hG) h₁))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hpart 0)
  change _ ≤ 3*C
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Sobolev.gradient_norm_sq]
  calc
    _ ≤ ∑ _ : Fin 3, C ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hpart i) _
    _ ≤ (3*C)^2 := by simp; nlinarith [sq_nonneg C]

end GraphRecovery

namespace CoreAtlas
variable (A : CoreAtlas M) (q : A.Index) (j : Fin A.nc)

abbrev transitionMap := A.cores j ∘ (A.chart q).symm

theorem transition_bound_exists :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A.transitionPatch q j,
      ‖D₁ (jac (A.transitionMap q j)) x‖ ≤ C := by
  let P := (A.chart q).symm.trans (A.cores j)
  have hc : ContinuousOn (D₁ (jac (A.transitionMap q j))) (A.transitionPatch q j) := by
    intro x hx
    have hs : x ∈ P.source := ⟨A.innerPatch_target q hx.1,(A.patch_maps q j hx).1⟩
    exact (continuousAt_D₁
      ((smooth_jac P.open_source (transition (A.atlas q) (A.core_atlas j))).contDiffAt
        (P.open_source.mem_nhds hs))).continuousWithinAt
  obtain ⟨C,hC⟩ := (A.transitionPatch_compact q j).exists_bound_of_continuousOn hc
  exact ⟨max C 0,le_max_right _ _,fun _ hx => (hC _ hx).trans (le_max_left _ _)⟩

def transitionCost := ∑ j : Fin A.nc, (A.transition_bound_exists q j).choose

theorem transitionCost_nonneg : 0 ≤ A.transitionCost q :=
  Finset.sum_nonneg fun j _ => (A.transition_bound_exists q j).choose_spec.1

theorem jacobian_bound {x : X} (hx : x ∈ A.transitionPatch q j) :
    ‖D₁ (jac (A.transitionMap q j)) x‖ ≤ A.transitionCost q :=
  ((A.transition_bound_exists q j).choose_spec.2 x hx).trans
    (Finset.single_le_sum (f := fun i => (A.transition_bound_exists q i).choose)
      (fun i _ => (A.transition_bound_exists q i).choose_spec.1) (Finset.mem_univ _))

def nearCost (Λ : ℝ) (B : ℝ≥0∞) := B.toReal + GraphRecovery.transferCost Λ B.toReal (A.transitionCost q)

theorem nearCost_ge {Λ : ℝ} (hΛ : 1 ≤ Λ) (B : ℝ≥0∞) : B.toReal ≤ A.nearCost q Λ B := by
  have hk := A.transitionCost_nonneg q
  have hl := one_pos.trans_le hΛ
  exact le_add_of_nonneg_right (by unfold GraphRecovery.transferCost; positivity)

end CoreAtlas

end Curvature.Weighted.Elliptic
