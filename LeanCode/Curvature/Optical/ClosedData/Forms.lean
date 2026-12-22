import Curvature.Optical.ClosedData.Vector
import Curvature.Optical.ClosedData.Coefficients

/-!
# Intrinsic forms and their spatial chart representatives

Definition `st:x3-098:closed-optical-data`. Every argument is an ambient
tangent vector. Projection, including in the derivative slot of a second
form, realizes the canonical extension from the screen.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Tensor (ofBilinear oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => ℝ × E

abbrev Tangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (p : ℝ × M) := ℝ × TangentSpace 𝓘(ℝ,E) p.2

def second (f : Vector d) (p : ℝ × M) (hp : p ∈ d.domain) : Tensor (Tangent E p) 0 2 :=
  letI := tangent_finite S p.2
  let P := (d.screen p hp).proj
  ofBilinear ((d.metric p).compl₁₂ ((f.derivative p).comp P) P)

def chi := d.second d.outgoing

def chiBar := d.second d.incoming

def kP (p : ℝ × M) (hp : p ∈ d.domain) : Tensor (Tangent E p) 0 2 :=
  -d.second d.timeVector p hp

def kappa (p : ℝ × M) (hp : p ∈ d.domain) : Tensor (Tangent E p) 0 1 :=
  (oneFormEquiv _).symm (-((d.metric p (d.timeVector.derivative p (d.V p))).comp
    (d.screen p hp).proj))

theorem second_apply (f : Vector d) (hp : p ∈ d.domain) (u v : Tangent E p) :
    letI := tangent_finite S p.2
    bilinear (d.second f p hp) u v =
      d.metric p (f.derivative p ((d.screen p hp).proj u)) ((d.screen p hp).proj v) :=
  letI := tangent_finite S p.2
  bilinear_ofBilinear _ _ _

theorem second_coordinates (f : Vector d) (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) (u v : Tangent E p) :
    letI := tangent_finite S p.2
    bilinear (d.second f p hp) u v =
      d.secondIn χ (f.rep χ) (coords χ p) (linear hχ hx u) (linear hχ hx v) := by
  letI := tangent_finite S p.2
  have he (w z) : d.metric p w z =
      d.metricIn χ (coords χ p) (linear hχ hx w) (linear hχ hx z) :=
    d.flat_coordinates hχ hp hx w z
  rw [d.second_apply,he,f.derivative_coordinates hχ hp hx,d.proj_coordinates hχ hp hx,
    d.proj_coordinates hχ hp hx]
  rfl

theorem chi_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u v : Tangent E p) :
    letI := tangent_finite S p.2
    bilinear (d.chi p hp) u v = d.chiIn χ (coords χ p) (linear hχ hx u) (linear hχ hx v) :=
  d.second_coordinates d.outgoing hχ hp hx u v

theorem chiBar_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u v : Tangent E p) :
    letI := tangent_finite S p.2
    bilinear (d.chiBar p hp) u v = d.chiBarIn χ (coords χ p) (linear hχ hx u) (linear hχ hx v) :=
  d.second_coordinates d.incoming hχ hp hx u v

private theorem neg_pair {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : Tensor W 0 2) (u v : W) : bilinear (-F) u v = -bilinear F u v := by
  simp only [bilinear_apply,value,map_neg]

theorem kP_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u v : Tangent E p) :
    letI := tangent_finite S p.2
    bilinear (d.kP p hp) u v = d.kPIn χ (coords χ p) (linear hχ hx u) (linear hχ hx v) := by
  letI := tangent_finite S p.2
  rw [kP,neg_pair]
  exact congrArg Neg.neg (d.second_coordinates d.timeVector hχ hp hx u v)

theorem kappa_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (v : Tangent E p) :
    oneFormEquiv _ (d.kappa p hp) v = d.kappaIn χ (coords χ p) (linear hχ hx v) := by
  have he (w z) : d.metric p w z =
      d.metricIn χ (coords χ p) (linear hχ hx w) (linear hχ hx z) :=
    d.flat_coordinates hχ hp hx w z
  rw [kappa,LinearEquiv.apply_symm_apply]
  change -d.metric p (d.timeVector.derivative p (d.V p)) ((d.screen p hp).proj v) = _
  rw [he,
    d.timeVector.derivative_coordinates hχ hp hx,d.linear_V hχ hp hx,d.proj_coordinates hχ hp hx]
  rfl

end Curvature.Optical.ClosedData
