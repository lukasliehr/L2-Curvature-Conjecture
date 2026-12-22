import Curvature.Initial.CapAmplitude.Weighted
import Curvature.Initial.CapDerivative.Geometry

/-!
# Compactness and boundedness of the differentiated amplitude

The spatial exterior value of the weighted symbol equals its
angular background. Its full differential in space therefore
vanishes on the strict exterior.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapAmplitude
open Angular (Sphere Space)
open StructuredSymbol (Pair Symbol weighted gradientSize)
open DiagonalCaps (Geometry Side)
open RicciCoordinates (Mat)
open CapFactor (Data tangent amplitude tangent_smooth)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3} (h : Data P s t b D E K Cco cT A)

theorem weighted_exterior (P : Pair) (b : Symbol P.G.R₀) (w : Sphere)
    (x : Space) (hx : P.G.R₀ < ‖x‖) : weighted P.G b 1 (x,w) = b.background w := by
  simp only [weighted,b.eq_background x w hx.le,P.G.a_exterior w hx.le,
    Complex.ofReal_one,one_pow,mul_one]

theorem exterior (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (A : Mat 3)
    (w : Sphere) (x : Space) (hx : P.G.R₀ < ‖x‖) : amplitude P s b A (x,w) = 0 := by
  have he := RowRegular.exterior_derivative (f := fun z => weighted P.G b 1 (z,w))
    (weighted_exterior P b w) x hx
  rw [amplitude,he,zero_apply]

theorem compact (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (A : Mat 3) :
    HasCompactSupport (amplitude P s b A) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:Space) P.G.R₀).prod (isCompact_univ (X := Sphere))) ?_
  rintro ⟨x,w⟩ hx
  exact ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (exterior P s b A w x h)),trivial⟩

include h

theorem smooth : ContMDiff I 𝓘(ℝ,ℂ) ∞ (amplitude P s b A) :=
  (RowRegular.partial_smooth (weighted_smooth h)).clm_apply
    ((tangent_smooth P s A).contMDiff.comp contMDiff_fst)

theorem bounded : Bounds.Bounded (amplitude P s b A) := by
  have hc := (smooth h).continuous
  obtain ⟨C,hC⟩ := (compact P s b A).exists_bound_of_continuous hc
  exact ⟨hc.measurable,max C 0,le_max_right ..,fun z => (hC z).trans (le_max_left ..)⟩

end Curvature.Initial.CapAmplitude
