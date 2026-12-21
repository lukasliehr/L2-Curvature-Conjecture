import Curvature.Graph.Residual.Basic
import Curvature.Graph.Tangency.Barrier

/-!
# An elliptic differential inequality for touching graphs

Keep the Hessian of the first graph fixed in the two lower-jet
expressions. Their difference is locally Lipschitz in height and
slope. The remaining term is precisely the Hessian of the difference
contracted against the inverse induced metric of the second graph.

See `sc:graph:tangency`.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Graph.Tangency

open Sobolev (axis)
open RicciCoordinates (Mat)
variable {G : MetricField} {O : Set Einstein.X} {Ω : Set X} {f g : X → ℝ} {x : X}

def principal (G : MetricField) (f : X → ℝ) (x : X) := A G (jet f f x)

theorem slope_sub (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hx : x ∈ Ω) :
    fderiv ℝ (g-f) x = fderiv ℝ g x - fderiv ℝ f x :=
  fderiv_sub ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))

theorem contracted_sub (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hx : x ∈ Ω) (h₁ : directEquation G f x) (h₂ : directEquation G g x) :
    contraction (principal G g x) (g-f) x = Q G (jet f f x) - Q G (jet g f x) := by
  have he : fderiv ℝ (g-f) =ᶠ[𝓝 x] fderiv ℝ g - fderiv ℝ f :=
    (ho.eventually_mem hx).mono fun _ hz => slope_sub ho hf hg hz
  have hd := (hg.fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt (ho.mem_nhds hx)
  have hc := (hf.fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt (ho.mem_nhds hx)
  have hh : Q G (jet f f x) = Q G (jet g g x) := (equation.mp h₁).trans (equation.mp h₂).symm
  rw [hh,contraction,he.fderiv_eq,fderiv_sub (hd.differentiableAt (by simp))
    (hc.differentiableAt (by simp)),Q,Q,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [principal,jet,A,lower,point,sub_apply]
  ring

theorem jet_distance (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hx : x ∈ Ω) :
    dist (jet f f x) (jet g f x) ≤ |(g-f) x| + ‖fderiv ℝ (g-f) x‖ := by
  rw [slope_sub ho hf hg hx,dist_comm]
  simp only [jet,Prod.dist_eq,dist_self,dist_eq_norm,Pi.sub_apply]
  exact max_le (by positivity) (max_le (by exact le_add_of_nonneg_right (norm_nonneg _))
    (max_le (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)))

theorem contact_slope (ho : IsOpen Ω) (hz : 0 ∈ Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (he : f 0 = g 0) (hn : ∀ x ∈ Ω, f x ≤ g x) :
    fderiv ℝ f 0 = fderiv ℝ g 0 := by
  have hm : IsLocalMin (g-f) 0 := by
    filter_upwards [ho.mem_nhds hz] with y hy
    simp only [Pi.sub_apply,he,sub_self]
    exact sub_nonneg.mpr (hn _ hy)
  have H := hm.hasFDerivAt_eq_zero
    (((hg.sub hf).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (g-f) 0 = 0 at H
  rwa [slope_sub ho hf hg hz,sub_eq_zero,eq_comm] at H

theorem residual (hG : Chart.IsMetricOn G O) (ho : IsOpen Ω) (hz : 0 ∈ Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (he : f 0 = g 0) (hn : ∀ x ∈ Ω, f x ≤ g x)
    (hm : ∀ x ∈ Ω, Einstein.point (g x) x ∈ O)
    (hp : ∀ x ∈ Ω, (directH G x (g x) (fderiv ℝ g x)).PosDef)
    (h₁ : ∀ x ∈ Ω, directEquation G f x) (h₂ : ∀ x ∈ Ω, directEquation G g x) :
    ∃ (W : Set X) (K : ℝ), IsOpen W ∧ 0 ∈ W ∧ W ⊆ Ω ∧ 0 ≤ K ∧
      ContinuousOn (principal G g) W ∧ (∀ x ∈ W, (principal G g x).PosDef) ∧
      ∀ x ∈ W, contraction (principal G g x) (g-f) x ≤
        K * (|(g-f) x| + ‖fderiv ℝ (g-f) x‖) := by
  have hj : jet f f 0 = jet g f 0 := by simp only [jet,he,contact_slope ho hz hf hg he hn]
  have hc := Q_smooth (z := jet g f 0) hG (hm 0 hz) (hp 0 hz)
  obtain ⟨K,U,hu,hL⟩ := (hc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have h₃ := (jet_continuous ho hf hf).continuousAt (ho.mem_nhds hz)
  have h₄ := (jet_continuous ho hg hf).continuousAt (ho.mem_nhds hz)
  have ht := inter_mem (ho.mem_nhds hz) (inter_mem
    (h₃.preimage_mem_nhds (show U ∈ 𝓝 (jet f f 0) by rwa [hj])) (h₄.preimage_mem_nhds hu))
  obtain ⟨W,hw,how,hw₀⟩ := _root_.mem_nhds_iff.mp ht
  have hs : W ⊆ Ω := hw.trans inter_subset_left
  refine ⟨W,K,how,hw₀,hs,K.coe_nonneg,?_,fun _ hx => (hp _ (hs hx)).inv,?_⟩
  · intro x hx
    have hh := (A_smooth (z := jet g g x) hG (hm x (hs hx)) (hp x (hs hx))).continuousAt
    exact hh.comp_continuousWithinAt ((jet_continuous ho hg hg).mono hs x hx)
  · intro x hx
    rw [contracted_sub ho hf hg (hs hx) (h₁ _ (hs hx)) (h₂ _ (hs hx))]
    refine (le_abs_self _).trans ?_
    rw [← Real.dist_eq]
    exact (hL.dist_le_mul _ (hw hx).2.1 _ (hw hx).2.2).trans
      (mul_le_mul_of_nonneg_left (jet_distance ho hf hg (hs hx)) K.coe_nonneg)

end Curvature.Graph.Tangency
