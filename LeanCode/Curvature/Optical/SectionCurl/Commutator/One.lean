import Curvature.Optical.SectionCurl.Commutator.Variation

/-!
# Commutator on a one-form

For `st:alignment:commutator` the first slot of a covariant
derivative is the differentiating direction. Keep the two
connection terms from the lower slots separate until the mixed
derivatives and the repeated terms cancel.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SectionCurl.Commutator

open Sharp (X)
open Chart (Form Lin)

abbrev One := Lin X ℝ

def raised (γ : Base → Form X) (ξ : Base → One) (z : Base) := (γ z).inverse (ξ z)

def timeOne (J : Time.Domain) (γ : Base → Form X) (ξ : Base → One) (z : Base) : One :=
  D J T ξ z - (ξ z).comp (A J γ z)

def gradOne (J : Time.Domain) (γ : Base → Form X) (ξ : Base → One) (z : Base) : Form X :=
  (fderivWithin ℝ ξ (strip J) z).comp (ContinuousLinearMap.inr ℝ ℝ X) -
    (ContinuousLinearMap.compL ℝ X X ℝ (ξ z)).comp (Γ γ z)

def timeTwo (J : Time.Domain) (γ : Base → Form X) (F : Base → Form X) (z : Base)
    (a b : X) :=
  D J T F z a b - (F z (A J γ z a) b + F z a (A J γ z b))

theorem timeOne_apply (J : Time.Domain) (γ : Base → Form X) (ξ : Base → One) (z : Base) (a : X) :
    timeOne J γ ξ z a = D J T ξ z a - ξ z (A J γ z a) := rfl

theorem gradOne_apply (J : Time.Domain) (γ : Base → Form X) (ξ : Base → One) (z : Base) (a b : X) :
    gradOne J γ ξ z a b = D J (Z a) ξ z b - ξ z (Γ γ z a b) := rfl

variable {J : Time.Domain} {γ : Base → Form X} {ξ : Base → One} {z : Base}

namespace Metric
variable (h : Metric J γ)
include h

theorem raised_pair (hz : z ∈ strip J) (ξ : Base → One) (a : X) :
    γ z a (raised γ ξ z) = ξ z a := by
  rw [h.symm hz,raised,(h.invertible hz).self_apply_inverse]

theorem timeOne_smooth (hξ : ContDiffOn ℝ ∞ ξ (strip J)) :
    ContDiffOn ℝ ∞ (timeOne J γ ξ) (strip J) :=
  (D_smooth T hξ).sub (hξ.clm_comp h.A_smooth)

theorem gradOne_smooth (hξ : ContDiffOn ℝ ∞ ξ (strip J)) :
    ContDiffOn ℝ ∞ (gradOne J γ ξ) (strip J) := by
  let L : Lin One (Lin (Lin X X) One) := ContinuousLinearMap.compL ℝ X X ℝ
  have hc : ContDiffOn ℝ ∞ (fun z => L (ξ z)) (strip J) := L.contDiff.comp_contDiffOn hξ
  exact ((hξ.fderivWithin (unique J) (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ X))).sub (hc.clm_comp h.Γ_smooth)

theorem D_gradOne (hξ : ContDiffOn ℝ ∞ ξ (strip J)) (hz : z ∈ strip J) (a b : X) :
    D J T (gradOne J γ ξ) z a b =
      D J T (D J (Z a) ξ) z b - (D J T ξ z (Γ γ z a b) + ξ z (B J γ z a b)) := by
  rw [← D_eval₂ T hz (h.gradOne_smooth hξ) a b]
  simp only [gradOne_apply]
  have hg := (h.Γ_smooth.clm_apply (contDiffOn_const (c := a))).clm_apply
    (contDiffOn_const (c := b))
  rw [D_sub _ hz ((D_smooth _ hξ).clm_apply contDiffOn_const) (hξ.clm_apply hg),
    D_eval _ hz (D_smooth _ hξ),D_apply _ hz hξ hg,D_eval₂ _ hz h.Γ_smooth]
  rfl

theorem D_timeOne (hξ : ContDiffOn ℝ ∞ ξ (strip J)) (hz : z ∈ strip J) (a b : X) :
    D J (Z a) (timeOne J γ ξ) z b =
      D J (Z a) (D J T ξ) z b - (D J (Z a) ξ z (A J γ z b) + ξ z (D J (Z a) (A J γ) z b)) := by
  rw [← D_eval _ hz (h.timeOne_smooth hξ) b]
  simp only [timeOne_apply]
  have ha := h.A_smooth.clm_apply (contDiffOn_const (c := b))
  rw [D_sub _ hz ((D_smooth _ hξ).clm_apply contDiffOn_const) (hξ.clm_apply ha),
    D_eval _ hz (D_smooth _ hξ),D_apply _ hz hξ ha,D_eval _ hz h.A_smooth]

theorem one (hξ : ContDiffOn ℝ ∞ ξ (strip J)) (hz : z ∈ strip J) (a b : X) :
    timeTwo J γ (gradOne J γ ξ) z a b - gradOne J γ (timeOne J γ ξ) z a b =
      -(gradOne J γ ξ z (A J γ z a) b) +
        (nablaK J γ z (raised γ ξ z) a b - nablaK J γ z b a (raised γ ξ z)) := by
  have hh := h.nablaA_pair hz a b (raised γ ξ z)
  have he := h.variation hz a b (raised γ ξ z)
  rw [h.raised_pair hz,nablaA,map_sub,map_add] at hh
  rw [h.raised_pair hz] at he
  rw [timeTwo,h.D_gradOne hξ hz,gradOne_apply J γ (timeOne J γ ξ),h.D_timeOne hξ hz,
    mixed hξ hz T,timeOne_apply,gradOne_apply J γ ξ _ a (A J γ z b)]
  linarith only [hh,he]

end Metric
end Curvature.Optical.SectionCurl.Commutator
