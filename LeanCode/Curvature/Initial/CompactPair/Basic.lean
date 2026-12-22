import Curvature.Initial.Rows.Basic
import Curvature.Initial.CapTests.Pointwise
import Curvature.Initial.ScalarAssembly.Operator
import Curvature.Initial.AuxiliaryMetric.Density

/-!
# The compact coefficient pairing

For `st:fd084-1:compact-pair`, both frequency measures are
restricted to the actual spectral sets. Normalization is counted
once on each side. The two-angle coefficient has no frequency
or normalization factors built in.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

abbrev Coefficient := Ambient → Sphere → Sphere → ℂ
abbrev Frequencies := Ambient × Ambient
abbrev Domain := Ambient × Sphere × Sphere

def spectral (P : Pair) : Set Frequencies := P.pair.left.spectral ×ˢ P.pair.right.spectral

def frequencies (P : Pair) : Measure Frequencies :=
  (volume.restrict P.pair.left.spectral).prod (volume.restrict P.pair.right.spectral)

def region (P : Pair) : Set Domain := univ ×ˢ (P.pair.left.cap ×ˢ P.pair.right.cap)

def onRegion (P : Pair) (M : Coefficient) :=
  (region P).indicator (fun z => M z.1 z.2.1 z.2.2)

structure Admissible (P : Pair) (M : Coefficient) : Prop where
  borel : Measurable (onRegion P M)
  uniform : ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ w ∈ P.pair.left.cap, ∀ z ∈ P.pair.right.cap,
    eLpNorm (fun x => M x w z) 1 P.G.volumeG ≤ A

def wave (u : Seed) (x ξ : Ambient) :=
  Complex.exp (Complex.I * (‖ξ‖:ℂ) * (u (x,unit ξ) : ℂ))

def oscillation (u : Seed) (q : Frequencies) (x : Ambient) :=
  wave u x q.1 * star (wave u x q.2)

def radii (q : Frequencies) := (‖q.1‖ : ℂ) * (‖q.2‖ : ℂ)

def amplitude (x : Ambient) (w z : Sphere) := P.b.value (x,w) * star (P.c.value (x,z))
def background (w z : Sphere) := P.b.background w * star (P.c.background z)

def adjoint (x : Ambient) (w z : Sphere) :=
  (Rows.onCaps P w z one_pos one_pos).divergence x

def output {A : Caps} (D : Side A) (G : Geometry) (b : Amplitude) (f : D.inputs) :=
  normalization • D.T G b f

variable (f : P.pair.left.inputs) (g : P.pair.right.inputs)

def mass (q : Frequencies) := P.pair.left.rep f q.1 * star (P.pair.right.rep g q.2)

def kernel (M : Coefficient) (z : Frequencies × Ambient) :=
  mass P f g z.1 / radii z.1 *
    (oscillation P.G.u z.1 z.2 * M z.2 (unit z.1.1) (unit z.1.2))

def I (M : Coefficient) :=
  (normalization : ℂ)^2 * ∫ z, kernel P f g M z ∂(frequencies P).prod P.G.volumeG

instance volume_locallyFinite (G : Geometry) : IsLocallyFiniteMeasure G.volumeG := by
  rw [G.volume_eq,Continuity.dV]
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    (show Continuous G.metric.J from continuousOn_univ.mp G.metric.J_regular.continuousOn)

instance finite_frequencies : IsFiniteMeasure (frequencies P) := by
  letI : IsFiniteMeasure (volume.restrict P.pair.left.spectral) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact P.pair.left.finite⟩
  letI : IsFiniteMeasure (volume.restrict P.pair.right.spectral) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact P.pair.right.finite⟩
  unfold frequencies
  infer_instance

theorem measurable_region : MeasurableSet (region P) :=
  MeasurableSet.univ.prod ((P.caps.cap_borel _).prod (P.caps.cap_borel _))

theorem ae_spectral : ∀ᵐ q ∂frequencies P, q ∈ spectral P := by
  rw [frequencies,Measure.prod_restrict]
  exact ae_restrict_mem (P.pair.left.spectral_borel.prod P.pair.right.spectral_borel)

theorem wave_norm (u : Seed) (x ξ : Ambient) : ‖wave u x ξ‖ = 1 := by
  rw [wave,mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal]

theorem oscillation_norm (u : Seed) (q : Frequencies) (x : Ambient) :
    ‖oscillation u q x‖ = 1 := by
  rw [oscillation,norm_mul,norm_star,wave_norm,wave_norm,one_mul]

end Curvature.Initial.CompactPair
