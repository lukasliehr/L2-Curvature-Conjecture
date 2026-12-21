import Curvature.Initial.ForcedStrip.Forcing.Weak
import Curvature.Initial.ForcedStrip.FirstNormal

/-!
# Products with the two weak normal derivatives

Lemma 49.16 (`st:initial-angular:r-forcing`). The normal derivative
of q is only in order minus one half. The tangential gradient of
r lies in the same space by the positive half-order bound on r.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (leafH componentsH components mixedH mixedComponents timeLp timeMeasure)
open Phase (coordinate)
open RicciCoordinates (form)
open VectorTrace (gradient_row regular_dP regular_component)

set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {w : Sphere} {τ : Types} {CL ε : ℝ} {g k : Field}
    {f : Ambient → ℝ} {V : Ambient → Ambient} {A : ℝ≥0∞}
    (H : Datum τ CL ε g k F)

include H

theorem gradient_negative (hf : Regular (F.S w) f) :
    mixedComponents F w 2 (-1/2) (coordinate (F.dP g w f)) ≤
      ENNReal.ofReal CL * mixedH F w 2 (1/2) f := by
  have hd := regular_dP H hf
  have hm : AEMeasurable (fun s => componentsH F w s (-1/2) (coordinate (F.dP g w f)))
      timeMeasure :=
    Finset.aemeasurable_fun_sum _ fun i _ => Measurable.scalar_ae (regular_component hd i) _
  refine Norms.time_le 2 _ hm (Measurable.scalar_ae hf _) fun s hs => ?_
  by_cases ht : leafH F w s (1/2) f = ⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)).ne']
    exact le_top
  rw [← vector_components]
  simpa only [show (1:ℝ)/2 - 1 = -1/2 by norm_num] using
    gradient_row H hf hs (by norm_num : (1:ℝ)/2 ∈ Icc (-1/2) 2) (lt_top_iff_ne_top.mpr ht)

theorem product_Nq (hf : Regular (F.S w) f) (hA : A < ⊤)
    (hu : ∀ᵐ s ∂timeMeasure, leafH F w s (1/2) f ≤ A) :
    mixedH F w 2 (-3/2) (f * F.nScalar g w (F.q g w)) ≤
      ENNReal.ofReal CL * A * ENNReal.ofReal (CL * ε) := by
  have hq := (H.inverse.joint_q H.ambient).restrict w
  have hb : mixedH F w 2 (-1/2) (F.nScalar g w (F.q g w)) ≤ ENNReal.ofReal (CL*ε) :=
    le_add_self.trans (H.low.lapse w)
  exact (scalar_product H hf (H.inverse.regular_nScalar H.ambient hq) hA hu
    (hb.trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul_right hb _)

theorem product_dPr (d : Direction w) (hV : Regular (F.S w) V) (hA : A < ⊤)
    (hu : ∀ᵐ s ∂timeMeasure, componentsH F w s (1/2) (coordinate V) ≤ A) :
    mixedH F w 2 (-3/2) (fun x => form (g x) (V x) (F.dP g w (F.r w g d) x)) ≤
      ENNReal.ofReal CL * A * (ENNReal.ofReal CL * F.A₁ w g d) := by
  have hr := H.inverse.regular_r H.ambient d
  have hh : mixedH F w 2 (1/2) (F.r w g d) ≤ F.A₁ w g d :=
    le_add_self.trans (le_self_add.trans le_self_add)
  have he := (gradient_negative H hr).trans (mul_le_mul_right hh _)
  have ht := he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.closure_finite d).1)
  exact (vector_product H hV (regular_dP H hr) hA hu ht).trans (mul_le_mul_right he _)

end Curvature.Initial.ForcedStrip.Forcing
