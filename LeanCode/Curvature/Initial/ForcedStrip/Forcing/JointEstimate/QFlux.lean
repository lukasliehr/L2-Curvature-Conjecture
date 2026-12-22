import Curvature.Initial.ForcedStrip.Forcing.Joint
import Curvature.Initial.ForcedStrip.Forcing.Weak.Lapse
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Divergence

/-!
# The divergence containing the negative half-order source

Lemma 49.16 (`st:initial-angular:r-forcing`). First act by the
reciprocal lapse on Nq. Then use W as a vector coefficient and
apply the divergence estimate at the lower endpoint. This keeps
both products at the original order of Nq.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame length dV times ricciLength)
open Low (vectorSize kArray)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp magnitude leafH mixedH stripLp
  stripSup componentsH components mixedComponents)
open Phase (coordinate)
open FirstNormal.Bulk (Estimate W_continuous)
open VectorTrace.Elliptic (normal_length form_le linear_le)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

open FirstNormal.Half (regular_smul multV vector_coefficient smooth_components smulPlan smul_plan)
open LapseMultipliers (scalar vector reciprocal)

namespace JointEstimate

def qFlux (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  F.nScalar g w (F.q g w) x • ((F.a g w x)⁻¹ • F.W w g d x)

def qFluxCost (CL : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal CL * (ENNReal.ofReal CL * ENNReal.ofReal (FirstNormal.multiplierCost CL) *
    ENNReal.ofReal (LapseMultipliers.constant CL)) * ENNReal.ofReal CL

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "p" => F.dP g w (F.a g w)
local notation "K" => F.kNN g k w
local notation "Y" => bracket F g w d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "M" => F.M₁ w g d
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

local notation "L₀" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "K₀" => ENNReal.ofReal (FirstNormal.multiplierCost CL)
local notation "U" => qFlux F g w d

include H

theorem regular_Q (z : Sphere) : Regular (F.S z) (F.nScalar g z (F.q g z)) :=
  H.inverse.regular_nScalar H.ambient ((H.inverse.joint_q H.ambient).restrict z)

theorem regular_weighted_Q (z : Sphere) :
    Regular (F.S z) (reciprocal F g z 1 * F.nScalar g z (F.q g z)) :=
  (VectorTrace.regular_prod (LapseMultipliers.regular H z 1) (regular_Q H z)).post
    (φ := fun t => t.1 * t.2) (contDiff_fst.mul contDiff_snd)

omit H in
theorem qFlux_eq (F : Phase) (g : Field) (d : Direction w) :
    qFlux F g w d =
      (reciprocal F g w 1 * F.nScalar g w (F.q g w)) • F.W w g d := by
  funext y
  change _ = ((F.a g w y)⁻¹^1 * F.nScalar g w (F.q g w) y) • F.W w g d y
  rw [qFlux,pow_one,mul_smul,smul_comm (F.nScalar g w (F.q g w) y) ((F.a g w y)⁻¹)]

theorem regular_qFlux : Regular S U := by
  rw [qFlux_eq]
  exact regular_smul (regular_weighted_Q H w) (H.inverse.regular_W H.ambient d)

theorem tangent_qFlux (hx : x ∈ S) : F.du w x (U x) = 0 := by
  rw [qFlux,map_smul,map_smul,FirstNormal.W_tangent H d hx,smul_zero,smul_zero]

theorem vector_negative (hs : s ∈ times 2) {V : Ambient → Ambient} {f : Ambient → ℝ}
    (hV : Regular S V) (hc : multV F g w V < ⊤)
    (hf : Regular S f) (ht : leafH F w s (-1/2) f < ⊤) :
    componentsH F w s (-1/2) (coordinate (f • V)) ≤
      C * multV F g w V * leafH F w s (-1/2) f := by
  have hv := vector_coefficient H hs hV
  obtain ⟨P⟩ := H.calculus.leaf.coefficient w s hs τ.vector τ.scalar τ.vector smulPlan
    (-1/2) (by norm_num) _ (smooth_components (hV.post vector.contDiff) s) (hv.trans_lt hc)
  rw [← vector_components,← scalar_components]
  have hfin : componentsH F w s (-1/2) (components (scalar ∘ f)) < ⊤ :=
    (scalar_components F w s _ f).trans_lt ht
  obtain ⟨Z,hZ⟩ := Leaf.finite_iff.mp hfin
  let t := fun j y => (scalar (f (F.X w (s,y))) j : ℂ)
  have hz : Leaf.Charts t Z := by
    refine ⟨fun i => ?_,hZ⟩
    exact (((hf.post scalar.contDiff).post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).post
      Complex.ofRealCLM.contDiff).smooth.comp_contDiff (F.chart w hs).1 (fun _ =>
        F.mem w ⟨hs,trivial⟩)
  refine le_trans ?_ ((P.smooth_estimate hz).trans (mul_le_mul_left (mul_le_mul_right hv _) _))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => congrArg (Norms.size (-1/2)) ?_)
  exact funext fun y => (smul_plan (g (F.X w (s,y))) (V (F.X w (s,y))) (f (F.X w (s,y))) i).symm

include hsmall

theorem weighted_Q (hs : s ∈ times 2) (ht : leafH F w s (-1/2) Q < ⊤) :
    leafH F w s (-1/2) (reciprocal F g w 1 * Q) ≤ L₀ * leafH F w s (-1/2) Q := by
  obtain ⟨P⟩ := LapseMultipliers.action H w hsmall hs (by decide : (1:ℕ) ∈ Icc 1 3)
    (by norm_num : |(-1:ℝ)/2| ≤ 1/2)
  obtain ⟨u,hu⟩ := Norms.finite_iff.mp ht.ne
  have hh := ((regular_Q H w).post Complex.ofRealCLM.contDiff).smooth.comp_contDiff
    (F.chart w hs).1 (fun _ => F.mem w ⟨hs,trivial⟩)
  have he := (P.smooth hh hu).size_eq
  refine le_trans (le_of_eq ?_) ((P.estimate u).trans_eq (congrArg (L₀ * ·) hu.size_eq.symm))
  exact Eq.trans (congrArg (Norms.size (-1/2)) (funext fun _ => Complex.ofReal_mul ..)) he

theorem qFlux_slice (hs : s ∈ times 2) (ht : leafH F w s (-1/2) Q < ⊤) :
    componentsH F w s (-1/2) (coordinate U) ≤ C * (K₀ * B) * L₀ * leafH F w s (-1/2) Q := by
  have hm := FirstNormal.multiplier_le H hsmall d
  have hb := FirstNormal.Half.first_finite H d
  have hu := weighted_Q H hsmall hs ht
  rw [qFlux_eq,mul_assoc _ L₀]
  exact (vector_negative H hs (H.inverse.regular_W H.ambient d)
    (hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)) (regular_weighted_Q H w) (hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht))).trans
      (mul_le_mul' (mul_le_mul_right hm _) hu)

theorem qFlux_bound :
    mixedH F w 2 (-3/2) (F.divP g w U) ≤ qFluxCost CL * δ * B := by
  have hq : mixedH F w 2 (-1/2) Q ≤ A := le_add_self.trans (H.low.lapse w)
  have hf := hq.trans_lt ENNReal.ofReal_lt_top
  have hu := regular_qFlux H d
  have hm : AEMeasurable (fun s => componentsH F w s (-1/2) (coordinate U)) timeMeasure :=
    Finset.aemeasurable_fun_sum _ fun i _ => Measurable.scalar_ae (VectorTrace.regular_component hu i) _
  have hb : mixedComponents F w 2 (-1/2) (coordinate U) ≤ C * (K₀ * B) * L₀ * A := by
    refine le_trans (time_ae_le hm hf ?_) (mul_le_mul_right hq _)
    filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
      finite_time_ae hf] with s hs ht using qFlux_slice H hsmall d hs ht
  refine (divergence_mixed H hu (fun _ hx => tangent_qFlux H d hx)
    (by norm_num : (-1:ℝ)/2 ∈ Icc (-1/2) (3/2))).trans ((mul_le_mul_right hb _).trans_eq ?_)
  rw [qFluxCost,ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  ring

end JointEstimate
end Curvature.Initial.ForcedStrip.Forcing
