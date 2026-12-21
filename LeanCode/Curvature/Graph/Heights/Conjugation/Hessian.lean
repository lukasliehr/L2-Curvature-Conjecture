import Curvature.Graph.Heights.Conjugation.Fields
import Curvature.Graph.Heights.Conjugation.Lift
import Curvature.Graph.Heights.Conjugation.Symmetric

/-!
# Smoothness into the symmetric L⁴ Hessians

The terms arising from the moving map are bounded continuous
coefficients. The unsymmetrized formula agrees with the resulting
symmetric class whenever the initial Hessian is symmetric a.e.
-/

open Filter MeasureTheory Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {L : Layout Y p.r p.R p.N} {S : Selection p L}
    {i : Index S} (P : Ball S i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E →L[ℝ] C(P.K,ℝ)) (J : E →L[ℝ] C(P.K,Slope)) (T : E →L[ℝ] Lp Hess 4 P.μ)

variable {W : Set First}

def congruence (r : Raw) : Hess →L[ℝ] Hess :=
  transform (inverse P r.1.2 r.1.1)

def offset (r : Raw) : Hess := correction P r.1.2 r.1.1 r.2.2

theorem congruence_smooth :
    ContDiffOn ℝ ∞ (congruence P) (invertible P) :=
  transform_smooth.comp_contDiffOn (inverse_smooth P)

def adjustedLp (z : Params E) : Lp Hess 4 P.μ :=
  applyLp P (substitute P (congruence P) (raw P V J z))
    (T z.2 - inject P 4 (substitute P (offset P) (raw P V J z)))

section Lift

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : G →L[ℝ] H)

private def pointwise (f : Lp G 4 P.μ) : Lp H 4 P.μ := L.compLpL 4 P.μ f

private theorem pointwise_smooth : ContDiff ℝ ∞ (pointwise P L) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Lp G 4 P.μ) (F := Lp H 4 P.μ)
    (L.compLpL 4 P.μ)

private theorem pointwise_comp {D : Set E} {f : E → Lp G 4 P.μ}
    (hf : ContDiffOn ℝ ∞ f D) : ContDiffOn ℝ ∞ (fun z => pointwise P L (f z)) D :=
  (pointwise_smooth P L).comp_contDiffOn hf

private theorem pointwise_ae (f : Lp G 4 P.μ) :
    (pointwise P L f : X → H) =ᵐ[P.μ] fun x => L (f x) := L.coeFn_compLpL f

end Lift

def symmetricLp (z : Params E) : Lp SymHess 4 P.μ :=
  pointwise P (G := Hess) (H := SymHess) symmetrize (adjustedLp P V J T z)

theorem maps_invertible :
    MapsTo (raw P V J) (domain P V J W) (valid P (invertible P)) :=
  fun _ hz x => (hz x).1

theorem adjustedLp_smooth :
    ContDiffOn ℝ ∞ (adjustedLp P V J T) (domain P V J W) := by
  have ha := (substitute_smooth P (invertible_open P) (congruence_smooth P)).comp
    (raw_smooth P V J).contDiffOn (maps_invertible P V J (W := W))
  have hb : ContDiffOn ℝ ∞ (fun z => substitute P (offset P) (raw P V J z))
      (domain P V J W) :=
    (substitute_smooth P (invertible_open P) (correction_smooth P)).comp
      (raw_smooth P V J).contDiffOn (maps_invertible P V J (W := W))
  exact multiply_smooth P (G := Hess) (H := Hess) ha
    ((last_smooth P T).contDiffOn.sub (inject_smooth P hb))

set_option backward.isDefEq.respectTransparency true in
theorem symmetricLp_smooth :
    ContDiffOn ℝ ∞ (symmetricLp P V J T) (domain P V J W) := by
  have h := pointwise_comp P (E := Params E) (G := Hess) (H := SymHess) symmetrize
    (f := adjustedLp P V J T) (D := domain P V J W) (adjustedLp_smooth P V J T)
  exact h

theorem adjustedLp_ae {z : Params E} (hz : z ∈ domain P V J W) :
    ∀ᵐ x ∂P.μ, ∀ hx : x ∈ P.K, adjustedLp P V J T z x =
      adjusted P z.1.2 x (J z.2 ⟨x,hx⟩) (T z.2 x) := by
  let a := substitute P (congruence P) (raw P V J z)
  let b := substitute P (offset P) (raw P V J z)
  have he := maps_invertible P V J hz
  have ha (x : X) : a x = congruence P (raw P V J z (retract P x)) :=
    substitute_apply P (invertible_open P) (congruence_smooth P) he x
  have hb (x : X) : b x = offset P (raw P V J z (retract P x)) :=
    substitute_apply P (invertible_open P) (correction_smooth P) he x
  filter_upwards [applyLp_ae P (V := Hess) (W := Hess) a (T z.2 - inject P 4 b),
    Lp.coeFn_sub (T z.2) (inject P 4 b),inject_ae P 4 b] with x hx h₁ h₂
  intro hk
  change applyLp P (V := Hess) (W := Hess) a (T z.2 - inject P 4 b) x = _
  rw [hx,h₁,Pi.sub_apply,h₂,ha,hb,show retract P x = ⟨x,hk⟩ from retract_fixed P ⟨x,hk⟩]
  rfl

theorem symmetricLp_ae {z : Params E} (hz : z ∈ domain P V J W)
    (ht : ∀ᵐ x ∂P.μ, ∀ a b, T z.2 x a b = T z.2 x b a) :
    ∀ᵐ x ∂P.μ, ∀ hx : x ∈ P.K, (symmetricLp P V J T z x).val =
      adjusted P z.1.2 x (J z.2 ⟨x,hx⟩) (T z.2 x) := by
  filter_upwards [pointwise_ae P (G := Hess) (H := SymHess) symmetrize (adjustedLp P V J T z),
    adjustedLp_ae P V J T hz,ht] with x hs hx hq
  intro hk
  unfold symmetricLp
  rw [hs,hx hk,symmetrize_eq (adjusted_symmetric P z.1.2 x _ hq)]

end Curvature.Graph.Heights.Conjugation
