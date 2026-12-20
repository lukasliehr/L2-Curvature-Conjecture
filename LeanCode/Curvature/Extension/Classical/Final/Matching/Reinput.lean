import Curvature.Extension.Classical.Final.Matching.Pointwise
import Curvature.Extension.Classical.Boundary.Assembly.Existence

/-!
# Reusing the global solution as an input

The closed-ball restrictions determine the two extended seed fields,
their weighted classes and the selected correction. All ball sizes are
preserved, and reusing the global solution returns both fields pointwise.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Residual Low Weighted
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 350000

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction} {d d' : Data}

theorem size_of_closed (hg : EqOn d'.g d.g (closedBall 0 1))
    (hk : EqOn d'.k d.k (closedBall 0 1)) (m : ℕ) : d'.D m = d.D m := by
  have he : d'.perturbation =ᵐ[vol (B 1)] d.perturbation := by
    filter_upwards [ae_restrict_mem (B 1).isOpen.measurableSet (μ := volume)] with x hx
    rw [Data.perturbation, Data.perturbation, hg (unitBall_subset hx)]
  have he' : d'.k =ᵐ[vol (B 1)] d.k := by
    filter_upwards [ae_restrict_mem (B 1).isOpen.measurableSet (μ := volume)] with x hx
      using hk (unitBall_subset hx)
  exact congrArg₂ (· + ·)
    ((finite_ball_data d'.contains d'.perturbation_smooth (m+2)).1.unweighted_congr he)
    ((finite_ball_data d'.contains d'.k_smooth (m+1)).1.unweighted_congr he')

theorem seed_of_closed (c : Choices) (hg : EqOn d'.g d.g (closedBall 0 1))
    (hk : EqOn d'.k d.k (closedBall 0 1)) : d'.seedClass c = d.seedClass c := by
  have hq : EqOn d'.perturbation d.perturbation (closedBall 0 1) := by
    intro x hx
    rw [Data.perturbation, Data.perturbation, hg hx]
  have h₁ : d'.qFree c = d.qFree c := Ball.extend_congr c.width_range.1 c.width_range.2 hq
  have h₂ : d'.kFree c = d.kFree c := Ball.extend_congr c.width_range.1 c.width_range.2 hk
  have ha := d'.seedClass_fst_ae c
  have hb := d'.seedClass_snd_ae c
  rw [h₁] at ha
  rw [h₂] at hb
  apply (WithLp.equiv 2 (A Sym × T Sym)).injective
  exact Prod.ext (Space.ext (on_top (ha.trans (d.seedClass_fst_ae c).symm)))
    (Space.ext (on_top (hb.trans (d.seedClass_snd_ae c).symm)))

namespace Fields

variable (w : Fields c d s)

def globalData : Data where
  domain := ⊤
  contains := subset_univ _
  g := w.g
  k := w.k
  g_smooth := w.g_smooth.contDiffOn
  k_smooth := w.k_smooth.contDiffOn
  positive := w.positive
  trace_zero := fun x _ => w.trace_zero x
  div_zero := fun x _ => (w.equations x).2
  scalar := fun x _ => (w.equations x).1

@[simp] theorem globalData_domain : w.globalData.domain = ⊤ := rfl
@[simp] theorem globalData_g : w.globalData.g = w.g := rfl
@[simp] theorem globalData_k : w.globalData.k = w.k := rfl

theorem globalData_D (m : ℕ) : w.globalData.D m = d.D m :=
  size_of_closed w.agree_g.1 w.agree_k.1 m

theorem globalData_seedClass : w.globalData.seedClass c = d.seedClass c :=
  seed_of_closed c w.agree_g.1 w.agree_k.1

theorem same_seed (w' : Fields c d' s) (he : d'.seedClass c = d.seedClass c) :
    w'.g = w.g ∧ w'.k = w.k := by
  have hi : selectedInput c d' s = selectedInput c d s :=
    congrArg (fun p : P => pair (selected s p) p) he
  have hv := w'.joined_rep
  rw [hi] at hv
  obtain ⟨hg,hk⟩ := hv.unique w.joined_rep
  refine ⟨?_,hk⟩
  funext x
  exact sub_left_inj.mp (congrFun hg x)

theorem reinput (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    ∃ w' : Fields c w.globalData s, w'.g = w.g ∧ w'.k = w.k := by
  have hs : w.globalData.seedClass c ∈ closedBall 0 (threshold τ K M) :=
    w.globalData_seedClass.symm ▸ hp
  obtain ⟨w'⟩ := fields h b hs
  exact ⟨w',w.same_seed w' w.globalData_seedClass⟩

theorem reversed (w' : Fields c d.reversed s) (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    w'.g = w.g ∧ w'.k = -w.k := by
  obtain ⟨hg,hk⟩ := joined_reversed h b hp
  refine ⟨hg, Measure.eq_of_ae_eq (μ := volume) ?_ w'.k_smooth.continuous
    w.k_smooth.continuous.neg⟩
  have he : matrixField w'.k =ᵐ[volume] matrixField (-w.k) := by
    rw [matrixField_neg]
    exact w'.k_ae.trans (hk.trans w.k_ae.symm.neg)
  filter_upwards [he] with x hx using Subtype.ext (entries.injective hx)

end Fields
end Curvature.Extension.Classical.Boundary
