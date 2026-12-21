import Curvature.Graph.Tangency.Minimum
import Curvature.Graph.Residual

/-!
# Local equality of ordered maximal graph solutions

For `sc:graph:tangency`, the ambient residual at the first contact
gives a linear inequality for the height difference. The local
strong minimum principle applies on the resulting open patch.
Equality of the slopes at contact follows from the one-sided order.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Graph.Tangency

variable {G : MetricField} {O : Set Einstein.X} {Ω : Set X} {f g : X → ℝ}

theorem graph (hG : Chart.IsMetricOn G O) (ho : IsOpen Ω) (hz : 0 ∈ Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (he : f 0 = g 0) (hn : ∀ x ∈ Ω, f x ≤ g x)
    (hm : ∀ x ∈ Ω, Einstein.point (g x) x ∈ O)
    (hp : ∀ x ∈ Ω, (directH G x (g x) (fderiv ℝ g x)).PosDef)
    (h₁ : ∀ x ∈ Ω, directEquation G f x) (h₂ : ∀ x ∈ Ω, directEquation G g x) :
    f =ᶠ[𝓝 (0:X)] g := by
  obtain ⟨W,K,hw,h₀,hs,hk,ha,hb,hc⟩ := residual hG ho hz hf hg he hn hm hp h₁ h₂
  have hh := strong_min hw h₀ ((hg.sub hf).mono hs) (sub_eq_zero.mpr he.symm)
    (fun x hx => sub_nonneg.mpr (hn x (hs hx))) ha hb hk hc
  exact hh.mono fun _ hx => (sub_eq_zero.mp hx).symm

theorem graph_ball (hG : Chart.IsMetricOn G O) (ho : IsOpen Ω) (hz : 0 ∈ Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (he : f 0 = g 0) (hn : ∀ x ∈ Ω, f x ≤ g x)
    (hm : ∀ x ∈ Ω, Einstein.point (g x) x ∈ O)
    (hp : ∀ x ∈ Ω, (directH G x (g x) (fderiv ℝ g x)).PosDef)
    (h₁ : ∀ x ∈ Ω, directEquation G f x) (h₂ : ∀ x ∈ Ω, directEquation G g x) :
    ∃ r : ℝ, 0 < r ∧ ball 0 r ⊆ Ω ∧ EqOn f g (ball 0 r) := by
  have h := graph hG ho hz hf hg he hn hm hp h₁ h₂
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) h)
  exact ⟨r,hr,hs.trans inter_subset_left,fun _ hx => (hs hx).2⟩

end Curvature.Graph.Tangency
