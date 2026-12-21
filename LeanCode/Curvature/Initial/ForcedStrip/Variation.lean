import Curvature.Initial.ForcedStrip.Calculus
import Curvature.Initial.ForcedStrip.Phase.Derivative
import Curvature.Angular.Arc.Circle

/-!
# Angular derivatives at fixed ambient points

Definition 49.5 (P1,Q). Take the derivative of the Cartesian
components at a fixed interior point of the strip. Use the
continuous restriction to each face. Density makes this
independent of how the field was extended outside the strip.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere greatCircle)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (stripLp stripSup timeSup leafH mixedH horizontal mixedComponents)

structure Direction (w : Sphere) where
  e : Ambient
  unit : ‖e‖ = 1
  tangent : ⟪w.val,e⟫ = 0

def Direction.arc {w : Sphere} (d : Direction w) :=
  greatCircle w d.e d.unit d.tangent

namespace Phase
variable (F : Phase) (w : Sphere)

theorem inside_dense : F.S w ⊆ closure (F.inside w) := by
  let V := Ioo (-2:ℝ) 2 ×ˢ (univ : Set Plane)
  have he : closure V = Continuity.box 2 := by
    unfold V Continuity.box Continuity.times Parabolic.Graph.strip
    rw [closure_prod_eq,closure_Ioo (by norm_num : (-2:ℝ) ≠ 2),closure_univ]
  have hc : ContinuousOn (F.X w) (closure V) := he.symm ▸ (F.smooth_X w).continuousOn
  have hm : MapsTo (F.X w) V (F.inside w) := by
    intro z hz
    have hz' : z ∈ Continuity.box 2 := ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
    exact ⟨F.mem w hz',(F.u_X w hz').symm ▸ hz.1⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hm.closure_of_continuousOn hc (he.symm ▸ hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def variation (d : Direction w) (A : Sphere → Ambient → E) (i : ℕ) (x : Ambient) : E :=
  limUnder (𝓝[F.inside w] x) (fun y => iteratedDeriv i (fun t => A (d.arc t) y) 0)

theorem variation_eq (d : Direction w) (A : Sphere → Ambient → E) (i : ℕ)
    {V : Ambient → E} (hc : ContinuousOn V (F.S w))
    (he : ∀ y ∈ F.inside w, V y = iteratedDeriv i (fun t => A (d.arc t) y) 0)
    {x : Ambient} (hx : x ∈ F.S w) : F.variation w d A i x = V x := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (F.inside_dense w hx)
  have ht : Tendsto V (𝓝[F.inside w] x) (𝓝 (V x)) :=
    (hc x hx).mono fun _ hz => hz.1
  exact (ht.congr' (eventually_mem_nhdsWithin.mono he)).limUnder_eq

variable (g : Field) (d : Direction w)

def v := F.variation w d (F.a g) 1
def r := F.nScalar g w (F.v w g d)
def secondLapse := F.variation w d (F.a g) 2
def W := F.variation w d (F.N g) 1
def Z := F.variation w d (F.N g) 2
def T₁ := F.variation w d (F.thetaArray g) 1
def T₂ := F.variation w d (F.thetaArray g) 2

def parabolicSize (ρ : ℝ) (φ : Ambient → ℝ) :=
  mixedH F w 2 (ρ+2) φ + timeSup (fun s => leafH F w s (ρ+1) φ) +
    mixedH F w 2 ρ (F.nScalar g w φ)

def ParabolicBound (CL ρ : ℝ) (φ : Ambient → ℝ) : Prop :=
  (∀ x ∈ F.P w (-2), φ x = 0) → mixedH F w 2 ρ (F.L g w φ) < ⊤ →
    F.parabolicSize w g ρ φ ≤ ENNReal.ofReal CL * mixedH F w 2 ρ (F.L g w φ)

end Phase

/-- The order on the forcing differs for all three comparisons. -/
structure AngularEstimates (CL : ℝ) (g : Field) (F : Phase) : Prop where
  first : ∀ w d, F.ParabolicBound w g CL 0 (F.v w g d)
  normal : ∀ w d, F.ParabolicBound w g CL (-3/2) (F.r w g d)
  second : ∀ w d, F.ParabolicBound w g CL (-1/2) (F.secondLapse w g d)

end Curvature.Initial.ForcedStrip
