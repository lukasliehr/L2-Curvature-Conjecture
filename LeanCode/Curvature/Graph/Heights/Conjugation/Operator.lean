import Curvature.Graph.Heights.Conjugation.Lift

/-!
# Smooth conjugated local operator on the full open domain

In Step 2 of `st:fd030-3:heights`, the weak Hessian enters
linearly. Every other input is continuous on the closed ball.
These two kinds of spatial regularity meet in a bounded bilinear
action with values in L⁴ on the original open ball.
-/

open Filter MeasureTheory Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {L : Layout Y p.r p.R p.N} {S : Selection p L}
    {i : Index S} (P : Ball S i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E →L[ℝ] C(P.K,ℝ)) (J : E →L[ℝ] C(P.K,Slope)) (T : E →L[ℝ] Lp Hess 4 P.μ)

variable {W : Set First} {A : First → Hess →L[ℝ] ℝ} {B : First → ℝ}
    (hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W) (hB : ContDiffOn ℝ ∞ B W)

def coeffA (A : First → Hess →L[ℝ] ℝ) (z : Params E) :=
  substitute P (principal P A) (raw P V J z)

def coeffB (A : First → Hess →L[ℝ] ℝ) (B : First → ℝ) (z : Params E) :=
  substitute P (lower P A B) (raw P V J z)

def operator (A : First → Hess →L[ℝ] ℝ) (B : First → ℝ) (z : Params E) : Lp ℝ 4 P.μ :=
  applyLp P (coeffA P V J A z) (T z.2) + inject P 4 (coeffB P V J A B z)

include hW hA

theorem coeffA_smooth :
    ContDiffOn ℝ ∞ (coeffA P V J A) (domain P V J W) :=
  (substitute_smooth P (admissible_open P hW) (principal_smooth P hA)).comp
    (raw_smooth P V J).contDiffOn (mapsTo_preimage _ _)

include hB

theorem coeffB_smooth :
    ContDiffOn ℝ ∞ (coeffB P V J A B) (domain P V J W) :=
  (substitute_smooth P (admissible_open P hW) (lower_smooth P hA hB)).comp
    (raw_smooth P V J).contDiffOn (mapsTo_preimage _ _)

theorem operator_smooth :
    ContDiffOn ℝ ∞ (operator P V J T A B) (domain P V J W) :=
  (multiply_smooth P (G := Hess) (H := ℝ) (coeffA_smooth P V J hW hA)
    (last_smooth P T).contDiffOn).add (inject_smooth P (coeffB_smooth P V J hW hA hB))

theorem smooth {s₀ : ℝ} {u₀ : E}
    (hbase : ∀ x : P.K, (x.val,s₀+V u₀ x,J u₀ x) ∈ W) :
    ContDiffAt ℝ ∞ (operator P V J T A B) ((s₀,0),u₀) :=
  (operator_smooth P V J T hW hA hB).contDiffAt ((domain_open P V J hW).mem_nhds
    (base_mem P V J hbase))

theorem operator_ae {z : Params E} (hz : z ∈ domain P V J W) :
    ∀ᵐ x ∂P.μ, ∀ hx : x ∈ P.K, operator P V J T A B z x =
      expression P A B z.1.1 z.1.2 x (V z.2 ⟨x,hx⟩) (J z.2 ⟨x,hx⟩) (T z.2 x) := by
  let a := coeffA P V J A z
  let b := coeffB P V J A B z
  have he : raw P V J z ∈ valid P (admissible P W) := hz
  have ha (x : X) : a x = principal P A (raw P V J z (retract P x)) :=
    substitute_apply P (admissible_open P hW) (principal_smooth P hA) he x
  have hb (x : X) : b x = lower P A B (raw P V J z (retract P x)) :=
    substitute_apply P (admissible_open P hW) (lower_smooth P hA hB) he x
  filter_upwards [Lp.coeFn_add (applyLp P a (T z.2)) (inject P 4 b),
    applyLp_ae P a (T z.2),inject_ae P 4 b] with x hx h₁ h₂
  intro hk
  unfold operator
  change (applyLp P a (T z.2) + inject P 4 b : Lp ℝ 4 P.μ) x = _
  rw [hx,Pi.add_apply,h₁,h₂,ha,hb,show retract P x = ⟨x,hk⟩ from retract_fixed P ⟨x,hk⟩]
  exact split P A B _ _ _ _ _ _

theorem operator_ae_of {z : Params E} (hz : z ∈ domain P V J W)
    {v : X → ℝ} {j : X → Slope} {q : X → Hess}
    (hv : ∀ x : P.K, V z.2 x = v x) (hj : ∀ x : P.K, J z.2 x = j x)
    (ht : (T z.2 : X → Hess) =ᵐ[P.μ] q) :
    (operator P V J T A B z : X → ℝ) =ᵐ[P.μ]
      fun x => expression P A B z.1.1 z.1.2 x (v x) (j x) (q x) := by
  filter_upwards [operator_ae P V J T hW hA hB hz,ht,
    ae_restrict_mem P.O.isOpen.measurableSet] with x hx hq hO
  rw [hx (P.subset hO),hv,hj,hq]

end Curvature.Graph.Heights.Conjugation
