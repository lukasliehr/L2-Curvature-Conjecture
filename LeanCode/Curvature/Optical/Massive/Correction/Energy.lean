import Curvature.Optical.Massive.Correction.Energy.Inclusion
import Curvature.Optical.Massive.Correction.Energy.Equation
import Curvature.Optical.Massive.Correction.Differentiation.Result

/-!
# The corrected gradient is an energy field

Step 2 of `st:a16-massive:correction`. Preserve the exact Bochner
representatives in both equations and use the differentiated
ambient inclusion of the given block for the output. The constants
do not involve division by the energy or by the small parameter.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Correction.Energy

open Sharp (X Cutoff time slab)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.TimeSlices (WeakTime)
open EnergySpace (clock clock_eq)
open FaceTraces (H V G Y Encoding LCost)
open Differentiation (Paths inputDerivative inputDerivative_bound input_weak)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C b m s A B R K : ℝ} {D : Block W}
    {ι : Type*} [Fintype ι] {p q : ι → ℕ} (J : Encoding W p q)
    {F : Family C₀ h η s} {M : ∀ t, Graph.Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z k : FaceTraces.CovectorData s b}
    (S : FaceTraces.System F M Λ z) (d : FaceTraces.Data s W m)
    (χ : Cutoff) {g : ℝ → H (G W)} {ξ : ℝ → V W}
    {u : ℝ × X → Ambient p q} {e : EnergySpace.Data F (J.bundle F) u}

include χ in
theorem result (hd : D.Clifford) (hE : FaceTraces.Estimates S k d A)
    (hU : ∀ t, d.p t = J.read.compLpL 2 volume (e.components.trace t))
    (hpath : Paths S d (inputDerivative J e) B ξ g) :
    ∃ (f : ℝ × X → G W) (out : EnergySpace.Data F (J.extra.bundle F) (J.extra.incl ∘ f)),
      (∀ t : Time s, out.components.trace t =
        J.extra.incl.toContinuousLinearMap.compLpL 2 volume (S.correctedGradient d t)) ∧
      (∀ᵐ t : Time s ∂intervalMeasure s, (fun x => out.components.derivative (t,x)) =ᵐ[volume]
        fun x => J.extra.incl (g t x)) ∧
      out.size ≤ ENNReal.ofReal (cost C₀ p (Slot.more q)) *
        (21 * ENNReal.ofReal A + ENNReal.ofReal (4 * LCost C b + 1) *
          (e.size + ENNReal.ofReal (2*B))) ∧
      ∀ᵐ t : Time s ∂intervalMeasure s, D.A.compLpL 2 volume (g t) +
        Complex.I • Hs.physical zero_le_one (ξ t) = inputDerivative J e t := by
  obtain ⟨f,out,ht,he,hn⟩ := included J S d χ hE hpath.gradientMem hpath.gradientWeak
  obtain ⟨hm,hb⟩ := inputDerivative_bound J e
  have hh := equation S d hd hE.corrected hpath.gradientMem hpath.mem hm
    hpath.gradientWeak hpath.weak (input_weak d J e hU)
  exact ⟨f,out,ht,EnergyProduct.ae_time he,hn.trans
    (mul_le_mul_right (add_le_add le_rfl (hpath.gradientBound.trans
      (mul_le_mul_right (add_le_add hb le_rfl) _))) _),EnergyProduct.ae_time hh⟩

def price (C₀ C b R K : ℝ) (p q : ι → ℕ) :=
  cost C₀ p (Slot.more q) * (21*R + (4*LCost C b+1)*(1+2*K*R))

theorem price_bound (hC : 0 ≤ C) (hb : 0 ≤ b) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hη : η ≤ 1) {x y : ℝ≥0∞} (hy : y < ⊤)
    (hx : x ≤ ENNReal.ofReal (cost C₀ p (Slot.more q)) *
        (21 * ENNReal.ofReal (R*y.toReal) + ENNReal.ofReal (4 * LCost C b + 1) *
          (y + ENNReal.ofReal (2*(K*η*(R*y.toReal)))))) :
    x ≤ ENNReal.ofReal (price C₀ C b R K p q * y.toReal) := by
  have hc := cost_pos C₀ p (Slot.more q)
  have hl : 0 ≤ LCost C b := by
    have := FaceTraces.quarticCost_pos
    unfold LCost
    positivity
  have hh : 2*(K*η*(R*y.toReal)) ≤ 2*K*R*y.toReal := by
    rw [mul_assoc (2*K),mul_assoc 2 K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK hη) (by positivity)) (by norm_num)
  refine hx.trans ?_
  rw [price,mul_assoc (cost _ _ _),add_mul,mul_assoc (21:ℝ),
    mul_assoc (4*LCost C b+1),add_mul 1,one_mul,
    ENNReal.ofReal_mul hc.le,ENNReal.ofReal_add (by positivity : 0 ≤ 21*(R*y.toReal)) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 21),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4*LCost C b+1),
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hy.ne]
  exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hh)) _)) _

end Curvature.Optical.Massive.Correction.Energy
