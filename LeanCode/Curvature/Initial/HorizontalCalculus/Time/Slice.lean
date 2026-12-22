import Curvature.Initial.HorizontalCalculus.Time.Identity
import Curvature.Initial.StripParabolic.Control

/-!
# Time variation on each horizontal slice

The lapse multiplies the normal derivative at order 1/2.
The two drift coefficients each contribute an extra ε.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip (Regular)
open ForcedStrip.Norms (leafH)
open IncomingMultipliers (embed)
open Horizontal.FourierDerivative (part)
open StripParabolic (Controlled Multiplies)

namespace Time
variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)
variable {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ)

theorem acts {m : Plane → ℝ} {M : ℝ} (h : Coeff m M) :
    Multiplies (embed m) M := by
  obtain ⟨A⟩ := h.2 0 (by norm_num)
  exact Multiplies.of_action ((norm_nonneg _).trans A.bound)
    (Complex.ofRealCLM.contDiff.comp h.1) h.2

include h hφ

theorem derivative (i : Fin 2) (y : Plane) :
    part i (embed (F.pullScalar w φ s)) y =
      (fderiv ℝ (F.pullScalar w φ s) y (axis i) : ℂ) := by
  have hh : ContDiff ℝ ∞ (F.pullScalar w φ s) :=
    HorizontalDerivatives.pull_smooth h.time (ForcedStrip.Leaf.smooth_of_regular hφ s)
  have he := Complex.ofRealCLM.hasFDerivAt.comp y
    (hh.differentiable (by simp) y).hasFDerivAt
  exact DFunLike.congr_fun he.fderiv (axis i)

theorem slice_bound (hn : leafH F w s (1/2) (F.nScalar g w φ) < ⊤)
    (hp : leafH F w s 2 φ < ⊤) :
    size (1/2) (embed (F.timePartial w φ s)) ≤
      ENNReal.ofReal C * leafH F w s (1/2) (F.nScalar g w φ) +
      ENNReal.ofReal (2 * C * d^2 * ε) * leafH F w s 2 φ := by
  let v (i : Fin 2) := embed (fun y => F.foot w (F.drift g w (F.X w (s,y))) i)
  let a := embed (fun y => F.a g w (F.X w (s,y)))
  let p := embed (F.pullScalar w φ s)
  let n := embed (F.pullScalar w (F.nScalar g w φ) s)
  have he : embed (F.timePartial w φ s) = a*n + ∑ i, v i * part i p := by
    funext y
    rw [Pi.add_apply,Pi.mul_apply,Finset.sum_apply]
    change (F.timePartial w φ s y : ℂ) = _
    rw [identity h hφ y,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.mul_apply,derivative h hφ,Complex.ofReal_mul]
  have hc : ContDiff ℝ ∞ p := Complex.ofRealCLM.contDiff.comp
    (HorizontalDerivatives.pull_smooth h.time (ForcedStrip.Leaf.smooth_of_regular hφ s))
  obtain ⟨N,hN⟩ := ForcedStrip.Norms.finite_iff.mp hn.ne
  obtain ⟨P,hP⟩ := ForcedStrip.Norms.finite_iff.mp hp.ne
  have hl : Controlled (1/2) (C * ‖N‖) (a*n) :=
    (acts h.lapse).2 (by norm_num) (Controlled.exact_norm hN)
  have hr : Controlled (1/2) (2 * (C * (d^2 * ε) * ‖P‖)) (∑ i, v i * part i p) := by
    apply Controlled.pair
    intro i
    exact (acts (h.drift i)).2 (by norm_num)
      (((Controlled.exact_norm hP).derivative hc i (by norm_num : (2:ℝ)-1 = 1)).lower
        (by norm_num : (1:ℝ)/2 ≤ 1))
  obtain ⟨U,hU,hu⟩ := hl.add hr
  have hC := zero_lt_one.trans_le h.one
  have hε := h.small.1
  rw [he,hU.size_eq,leafH,hN.size_eq,leafH,hP.size_eq,← ofReal_norm,← ofReal_norm,
    ← ofReal_norm,← ENNReal.ofReal_mul hC.le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hu.trans_eq (by ring))

end Time

end Curvature.Initial.HorizontalCalculus
