import Curvature.Extension.Classical.Final.Matching
import Curvature.Extension.Classical.Final.Low
import Curvature.Extension.Classical.Final.Metric
import Curvature.Extension.Classical.Final.Tame
import Curvature.Extension.Classical.Final.Dyadic

/-!
# The simultaneous conclusions of the smooth extension theorem

`repair:classical-extension:theorem`. All assertions refer to a single
choice of smooth representatives. The Riemannian metric uses exactly
their Cartesian coefficients.
-/

open Filter MeasureTheory Metric Set Manifold Curvature.Extension.Selection
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.Extension.Classical.Final

open Boundary Low Residual
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

variable {c : Choices} {s : Param → Correction} {d : Data}

/-- Item (1), including the derivative traces at every point of the sphere. -/
def Geometric (w : Fields c d s) : Prop :=
  w.Pointwise ∧ (∀ r : ℝ, r = 1 ∨ r = -1 → w.Signed r) ∧
  ∃ h : IsRiemannian 𝓘(ℝ, X) (metricField w.g),
    (∀ x y : X, Real.sqrt (1/2) * ‖x-y‖ ≤ h.dist x y ∧
        h.dist x y ≤ Real.sqrt (3/2) * ‖x-y‖) ∧
    h.SequentiallyComplete ∧ @CompleteSpace X h.metric.toUniformSpace

/-- Item (2) with the multi-index norms and uniform pointwise decay. -/
def LowOrder (w : Fields c d s) (Cext : ℝ) : Prop :=
  multiNorm ⊤ 2 (-1/2) (fun x => w.g x - eSym) + multiNorm ⊤ 1 (-3/2) w.k ≤
    ENNReal.ofReal Cext * d.δ ∧
  ∀ x, p x ^ (1 / 2 : ℝ) * ‖w.g x - eSym‖ ≤ Cext * d.δ.toReal

/-- Item (3) at every integer order with the displayed shift of the data. -/
def Tame (w : Fields c d s) (Ctame : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    multiNorm ⊤ j (-1/2) (fun x => w.g x - eSym) +
      multiNorm ⊤ (j-1) (-3/2) w.k ≤ ENNReal.ofReal (Ctame j) * d.D (j-2)

/-- Items (5) and (6), including all real scales and the transition shell. -/
def Annular (w : Fields c d s) (Cext : ℝ) (Cann : ℕ → ℝ) : Prop :=
  (∑' j : ℕ, envelope d.δ.toReal (j+3) ^ 2) ≤ Cext * d.δ.toReal ^ 2 ∧
  ∀ m : ℕ,
    AnnulusBound (fun x => w.g x - eSym) w.k m c.α (Cann m) d.δ.toReal ∧
    (∀ j : ℕ, 3 ≤ j →
      holderNorm shellA m c.α (fun x => w.g (Curvature.Extension.Classical.radius j • x) - eSym) +
        holderNorm shellA m c.α (fun x => Curvature.Extension.Classical.radius j • w.k (Curvature.Extension.Classical.radius j • x)) ≤
      ENNReal.ofReal (Cann m * Curvature.Extension.Classical.radius j ^ (-1 / 2 : ℝ) * envelope d.δ.toReal j)) ∧
    holderNorm shellTransition m c.α (fun x => w.g x - eSym) +
      holderNorm shellTransition m c.α w.k ≤ ENNReal.ofReal (Cann m * d.δ.toReal)

def Conclusion (w : Fields c d s) (Cext : ℝ) (Ctame Cann : ℕ → ℝ) : Prop :=
  Geometric w ∧ LowOrder w Cext ∧ Tame w Ctame ∧ Annular w Cext Cann

theorem geometric {K : ℝ} {M : ℕ → ℝ} (h : Estimates c K M) (b : Branch c K M s)
    (w : Fields c d s) (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) : Geometric w :=
  ⟨w.pointwise, w.signed h b hp, complete_metric w.g_smooth w.elliptic⟩

theorem annular {Cext : ℝ} {Cann : ℕ → ℝ} (w : Fields c d s) (hc : 2 ≤ Cext)
    (hp : ∀ m, 0 < Cann m)
    (ha : ∀ m, AnnulusBound (fun x => w.g x - eSym) w.k m c.α (Cann m) d.δ.toReal) :
    Annular w Cext Cann :=
  ⟨envelope_sum_sq_bound _ (by linarith), fun m => ⟨ha m, (ha m).dyadic,
    (ha m).transition c.α_range.1.le w.joined_rep.upper w.k_smooth (hp m).le ENNReal.toReal_nonneg⟩⟩

def tameSequence (B Cann : ℕ → ℝ) (j : ℕ) := tameConstant (j-2) (B (j-2)) (Cann j)

theorem tameSequence_pos {B Cann : ℕ → ℝ} (hb : ∀ m, 0 < B m) (hp : ∀ m, 0 < Cann m)
    (j : ℕ) : 0 < tameSequence B Cann j :=
  tameConstant_pos _ (hb _).le (hp _).le

theorem tame {B Cann : ℕ → ℝ} (w : Fields c d s)
    (hb : ∀ m, 0 < B m) (hp : ∀ m, 0 < Cann m)
    (hpath : ∀ m, pathSum c d s m ≤ B m * (d.D m).toReal)
    (ha : ∀ m, AnnulusBound (fun x => w.g x - eSym) w.k m c.α (Cann m) d.δ.toReal) :
    Tame w (tameSequence B Cann) := by
  intro j hj
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 2 m]
  exact tame_bound w m (hb m).le (hp _).le (hpath m) (ha _)

end Curvature.Extension.Classical.Final
