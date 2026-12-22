import Curvature.Initial.NarrowCap.Partial

/-!
# The modified amplitude on a cap

For `st:initial-coercivity:narrow-cap`, control the original
angular phase after subtracting the centre linear map. There is
no choice of auxiliary vector in the measurable integrand.
Inactive spatial points require only the zero amplitude.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.NarrowCap
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart lift)
open Coercivity (velocity gradient size smallDisk)
open Inversion (Seed)
open Bounds (Φ)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Rectangular (Point)

def phaseExp {ν : Sphere} (b : Frame ν) (p : Seed) (Λ h : ℝ) (x : Space) (u : Point) :=
  Complex.exp (phase Λ h (residual b p x) u)

def amplitudeCost (B R C : ℝ) :=
  (8 + phaseCost B R) * expCost (phaseCost B R * C) 3

theorem amplitudeCost_pos {B R C : ℝ} (hb : 2 ≤ B) (hr : 1 ≤ R) (hc : 0 ≤ C) :
    0 < amplitudeCost B R C :=
  mul_pos (add_pos (by norm_num) (phaseCost_pos hb hr))
    (expCost_pos (mul_nonneg (phaseCost_pos hb hr).le hc) _)

variable {ν : Sphere} (b : Frame ν) {B R Λ h C A δ : ℝ} (s : Scales B R Λ h) {p : Seed}
    (hp : Smooth p) {x : Space}

theorem phase_eq (b : Frame ν) (p : Seed) (Λ h : ℝ) (x : Space) (u : Point) :
    phase Λ h (residual b p x) u =
      ((Λ * u.1 * residual b p x (h • u.2) : ℝ) : ℂ) * Complex.I := by
  simp only [phase,radial,Complex.ofReal_mul]
  ring

theorem phase_norm (b : Frame ν) (p : Seed) (Λ h : ℝ) (x : Space) (u : Point) :
    ‖phaseExp b p Λ h x u‖ = 1 := by
  rw [phaseExp,phase_eq,Complex.norm_exp_ofReal_mul_I]

include s hp

theorem modified {f : Point → ℂ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hf : Nonempty (Rectangular.Bounds (1/B) (B-1/B) R A f))
    (hact : (∃ u ∈ domain B R, f u ≠ 0) → AffineBound p x C) :
    Nonempty (Rectangular.Bounds (1/B) (B-1/B) R (amplitudeCost B R C * A)
      (fun u => phaseExp b p Λ h x u * f u)) := by
  rw [← Good.iff_bounds] at hf ⊢
  have hk := phaseCost_pos s.ratio s.radius
  have he := expCost_pos (mul_nonneg hk.le hc) 3
  by_cases h : ∃ u ∈ domain B R, f u ≠ 0
  · have hh := (phase_good s b hp hc (hact h)).cexp (by positivity)
      (fun u _ => (phase_norm ..).le)
    refine (Good.mul he.le ha hh hf).mono ?_
    change 2^3 * (expCost (phaseCost B R*C) 3 * A) ≤ _
    rw [amplitudeCost,add_mul,add_mul]
    exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right (by positivity))
  · have hh := (Good.zero (l := 1/B) (L := B-1/B) (R := R) [2,1,0]).mono
      (mul_nonneg (amplitudeCost_pos s.ratio s.radius hc).le ha)
    refine hh.congr fun u hu => ?_
    have heq : f u = 0 := Classical.byContradiction fun hn => h ⟨u,hu,hn⟩
    simp only [heq,mul_zero]

theorem error (hd : δ ∈ Icc 0 C) (hf : AffineBound p x δ) :
    Nonempty (Rectangular.Bounds (1/B) (B-1/B) R (amplitudeCost B R C * δ)
      (fun u => phaseExp b p Λ h x u - 1)) := by
  have hk := phaseCost_pos s.ratio s.radius
  have he := expCost_pos (mul_nonneg hk.le (hd.1.trans hd.2)) 3
  have hg := phase_good s b hp hd.1 hf
  have hz := (Classical.choice (Good.iff_bounds.mp hg)).value
  have hu (u) (hv : u ∈ domain B R) :
      ‖phaseExp b p Λ h x u - 1‖ ≤ phaseCost B R * δ := by
    refine le_trans ?_ (hz.bound _ hv)
    rw [phaseExp,phase_eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    simpa [PhaseExponential.e] using PhaseExponential.bound
      (Λ * u.1 * residual b p x (h • u.2)) 0
  rw [← Good.iff_bounds]
  refine (hg.difference (mul_nonneg hk.le hd.1)
    (mul_le_mul_of_nonneg_left hd.2 hk.le) (fun u _ => (phase_norm ..).le) hu).mono ?_
  change expCost (phaseCost B R*C) 3 * (phaseCost B R * δ) ≤ _
  rw [amplitudeCost,add_mul,add_mul]
  exact le_trans (le_of_eq (by ring))
    (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) he.le) hd.1))

end Curvature.Initial.NarrowCap
