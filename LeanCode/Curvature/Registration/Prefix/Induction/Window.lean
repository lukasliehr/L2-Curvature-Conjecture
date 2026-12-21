import Curvature.Registration.Prefix.Induction.Inputs

/-!
# The two endpoint comparisons at the next order

Use the lower-order bounds on this family. The factor involving
the final physical size is multiplied by the initial physical
curvature, which supplies the smallness needed at the endpoint.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Induction
open Sequence (ellTwo)
open Extension.Classical (Choices Setup)

universe u v w z a b k
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ Tlow : ℝ} {m j : ℕ}
    {V : Family.Witness.{u,v,w,z,a,b} s cStar Cext M}
    {A : NormalizedInput.{a,b} s cStar Cext M η}
    {B : Terminal.Bounds.{a,b,z,z,v,w} A}
    {P : Parameters V A B} {hK : 0 ≤ K} {hv : 0 < v₀}
    {X : PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m}
    {l t : X.W.J} {hlt : l < t} {ι : Type k} (Z : P.Registered hK hv X l t hlt ι)

def thickness (_Z : P.Registered hK hv X l t hlt ι) := V.F.ℓ (X.intervalWindow l t hlt).d

def energyEstimate (j : ℕ) (E : ℝ≥0∞) : Prop :=
  ∀ i, let I := Z.family.I i
       I.Y j ≤ E * (I.jetInput j + ENNReal.ofReal (√(thickness Z)) * I.boxNorm (j-1) +
         ENNReal.ofReal (√(thickness Z)) * I.Y j)

variable {E : ℝ≥0∞} (he : E < ⊤) (init : ℝ) (σ : Stage)
    (hj : 1 ≤ j) (hm : j ≤ m) (hs : σ.τ ≤ 1) (h : prior (P := P) X (j-1) σ)
    (hY : earlier Z j σ) (hE : energyEstimate Z j E)
    (ht : thickness Z ≤ (factors P j E he init).τ j σ η)

include hj hm hs h hY hE ht

theorem on_window :
    familySize Z j ≤ ENNReal.ofReal ((factors P j E he init).L j σ) *
      (ENNReal.ofReal (X.Q j) + ENNReal.ofReal (X.h j l) +
        ENNReal.ofReal (√(thickness Z)) * ENNReal.ofReal (X.h 0 l) *
        (ENNReal.ofReal (X.h j t) + ENNReal.ofReal η)) := by
  letI := Z.family.index
  have ha := Jets.setting Z hj
  have hg := ha.first_flux
  rw [X.jetSize] at hg
  rw [X.ofReal_Q hm,X.ofReal_h hm,X.ofReal_h hm,X.ofReal_h (Nat.zero_le m)]
  refine (factors P j E he init).local_bound σ A.size hs ht
    (I := fun i => (Z.family.I i).jetInput j) (X := fun i => (Z.family.I i).boxNorm (j-1))
    (lower Z σ hj hm h hY) (lower_sum Z σ hY) ?_ (incoming Z hj)
    (fun i => budget_bound Z i le_rfl) hg (fun i => ha.Y_finite i _) hE
      (reference_term Z hj)
  intro i
  exact (lower_total (W := fun q i => (Z.family.I i).Y q) hj i).le

theorem one_step : X.h j t ≤ (factors P j E he init).U j σ * (X.Q j + X.h j l) := by
  have ho : ENNReal.ofReal (X.h j t) ≤ ENNReal.ofReal (Jets.terminalFactor V.F P.ME j) *
      familySize Z j := by
    rw [X.ofReal_h hm]
    exact outgoing Z hj
  exact (factors P j E he init).advance_endpoint σ A.size hs ht
    (X.Q_nonneg j) (X.h_nonneg j l) (X.h_nonneg j t) (X.h_nonneg 0 l)
    (X.h_mono (Nat.zero_le j) hm l) (X.h_zero l)
    (on_window Z he init σ hj hm hs h hY hE ht) ho

theorem family_step (δ : ℝ)
    (hu : ∀ s : X.W.J, X.h j s ≤
      (factors P j E he init).globalFactor j σ η δ Tlow * X.Q j) :
    familySize Z j ≤
      ENNReal.ofReal ((factors P j E he init).advance j σ η δ Tlow P.size.1).C * X.Qₑ j := by
  rw [← X.ofReal_Q hm]
  exact (factors P j E he init).advance_family σ A.size hs ht δ Tlow
    (X.Q_nonneg j) (X.h_nonneg j l) (X.h_nonneg j t) (X.h_nonneg 0 l)
    (X.h_mono (Nat.zero_le j) hm l) (X.h_zero l) (hu l) (hu t)
    (on_window Z he init σ hj hm hs h hY hE ht)

end Curvature.Registration.Prefix.Induction
