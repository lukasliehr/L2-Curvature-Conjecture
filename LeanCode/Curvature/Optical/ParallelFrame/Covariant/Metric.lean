import Curvature.Optical.SectionCurl.Commutator.Rotation

/-!
# Differentiating the squared section norm of a one-form

For `st:fd096-1:frame-covariant`, obtain both scalar derivative
identities directly in the transported chart. Differentiate the
pairing with the raised covector to include the inverse metric
variation in each direction.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SectionCurl.Commutator

open Sharp (X)
open Chart (Form)

def square (γ : Base → Form X) (ξ : Base → One) (z : Base) :=
  ξ z (raised γ ξ z)

namespace Metric
variable {J : Time.Domain} {γ : Base → Form X} {ξ : Base → One} {z : Base}
    (h : Metric J γ)
include h

theorem raised_smooth (hξ : ContDiffOn ℝ ∞ ξ (strip J)) :
    ContDiffOn ℝ ∞ (raised γ ξ) (strip J) := by
  have hi : ContDiffOn ℝ ∞ (fun y => (γ y).inverse) (strip J) :=
    fun z hz => (h.invertible hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (h.smooth z hz)
  exact hi.clm_apply hξ

theorem square_smooth (hξ : ContDiffOn ℝ ∞ ξ (strip J)) :
    ContDiffOn ℝ ∞ (square γ ξ) (strip J) :=
  hξ.clm_apply (h.raised_smooth hξ)

theorem square_deriv (hξ : ContDiffOn ℝ ∞ ξ (strip J)) (hz : z ∈ strip J) (v : Base) :
    D J v (square γ ξ) z =
      2 * D J v ξ z (raised γ ξ z) - D J v γ z (raised γ ξ z) (raised γ ξ z) := by
  have hr := h.raised_smooth hξ
  have he : EqOn (fun q => γ q (raised γ ξ q) (raised γ ξ q)) (square γ ξ) (strip J) :=
    fun _ hq => h.raised_pair hq _ _
  have hh := D_congr v hz he
  unfold square at hh ⊢
  rw [D_bilinear v hz h.smooth hr hr,D_apply v hz hξ hr,
    h.symm hz (raised γ ξ z) (D J v (raised γ ξ) z),h.raised_pair hz] at hh
  rw [D_apply v hz hξ hr]
  linarith only [hh]

theorem square_time (hξ : ContDiffOn ℝ ∞ ξ (strip J)) (hz : z ∈ strip J) :
    D J T (square γ ξ) z = 2 * timeOne J γ ξ z (raised γ ξ z) := by
  rw [h.square_deriv hξ hz,h.compatible_time hz,h.symm hz (raised γ ξ z),
    h.raised_pair hz,timeOne_apply]
  ring

theorem square_space (hξ : ContDiffOn ℝ ∞ ξ (strip J)) (hz : z ∈ strip J) (v : X) :
    D J (Z v) (square γ ξ) z = 2 * gradOne J γ ξ z v (raised γ ξ z) := by
  rw [h.square_deriv hξ hz,h.compatible_space hz,h.symm hz (raised γ ξ z),
    h.raised_pair hz,gradOne_apply]
  ring

end Metric
end Curvature.Optical.SectionCurl.Commutator
