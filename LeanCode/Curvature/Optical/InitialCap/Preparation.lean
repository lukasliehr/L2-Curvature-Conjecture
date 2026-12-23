import Curvature.Initial.ForcedStrip.Phase.Image
import Curvature.Optical.PreparedInitial.Seed

/-!
# Common preparation for the angular cap estimates

Definition `st:fg062-2:preparation`. The choices of a cap seed contain the choices of its strips.
Below the graph threshold a cap input determines the normalized pairs, the incoming heights,
their levels and inverse, and the cut off phase.
-/

open Set Matrix Manifold
open scoped ContDiff Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere)
open Parabolic.Graph (Ambient)
open Annulus (CutoffInput Parameters)
open StripSelection (Frame)
open Continuity (box)
open PreparedInitial.Seed (Choices)

set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Part (1). The choices made before the input. -/
theorem preparation_choices (P : Choices p) :
    (1 ≤ P.strip.Cdata ∧ √2 * P.strip.Cdata ≤ P.strip.Cp ∧
      ∀ D : CutoffInput p, Annulus.Defects.Conclusion D P.strip.Cdata P.strip.T) ∧
    Improvement.Witness p P.strip.Cp P.strip.D₀ P.strip.CL P.strip.CG P.strip.εL ∧
    P.strip.dyadic.profiles.N = 64 ∧ P.strip.dyadic.cutoff = Heat.Bands.Cutoff.standard ∧
    CutoffData.types.members = {(0,0),(1,0),(0,1),(1,1),(0,2)} ∧
    P.threshold = min P.strip.εL
      (min 1 (Parabolic.Continuation.Threshold.ε / (3*P.strip.Cp))) ∧ 0 < P.threshold :=
  ⟨⟨P.strip.one,P.strip.dominates,P.strip.normalized⟩,P.strip.witness,P.profiles.2.2.1,
    P.standard,rfl,P.threshold_eq,P.threshold_pos⟩

/-- Part (2). The size and the normalized pairs of a cap input. -/
theorem preparation_input (D : CutoffInput p) :
    (D.d.η = Cap.integer (Weighted.vol (Extension.Classical.B 1)) 2
        (fun x => D.d.g x - Extension.Classical.eSym) +
      Cap.integer (Weighted.vol (Extension.Classical.B 1)) 1 D.d.k ∧ D.d.η.toReal ≤ p.η₁) ∧
    ∀ x : Ambient, D.h x = D.g₀ ((4:ℝ) • x) ∧ D.l x = (4:ℝ) • D.k₀ ((4:ℝ) • x) ∧
      D.g x = 1 + p.cut.χ ((4:ℝ) • x) • (D.h x - 1) ∧
      D.k x = Extension.Classical.project (D.g x) (p.cut.χ ((4:ℝ) • x) • D.l x) :=
  ⟨⟨Cap.input_size D,D.small_real⟩,Cap.fields D⟩

/-- Part (3). The incoming heights, their levels and inverse, and the seed. -/
theorem preparation_graph (P : Choices p) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (B : Frame) :
    let F := P.graph D hs B
    (∀ w, F.Q w = B.Q w ∧ euclideanOperator (F.Q w) (Sobolev.axis 2) = w.val ∧
      ∃ (T : WithTop ℝ) (G : Continuity.Incoming (Local.rotate (B.Q w) D.g)
        (Local.rotate (B.Q w) D.k) T), ((2:ℝ) : WithTop ℝ) < T ∧
          F.f w = G.solution.f ∧ F.dt w = G.solution.dt) ∧
    (∀ w y, F.f w (-2,y) = -2) ∧ (∀ w, ∀ z ∈ box 2, 0 < F.dt w z) ∧
    (∀ w, ∀ s ∈ Icc (-2:ℝ) 2, F.P w s = range fun y => F.X w (s,y)) ∧
    (∀ w, ∀ z ∈ box 2, F.u (F.X w z,w) = z.1) ∧
    (∀ x w, P.U D hs B (x,w) = ⟪x,w.val⟫ + P.spatial.φ x * (F.u (x,w) - ⟪x,w.val⟫)) ∧
    (∀ x : Ambient, 3/2 ≤ ‖x‖ → ∀ w : Sphere, P.U D hs B (x,w) = ⟪x,w.val⟫) ∧
    ContMDiff (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (P.U D hs B) := by
  intro F
  refine ⟨fun w => ⟨rfl,F.last w,_,((P.strip.uniform D hs).member (B.Q w) (B.orthogonal w)).graph,
      ((P.strip.uniform D hs).member (B.Q w) (B.orthogonal w)).later,rfl,rfl⟩,
    fun w => (P.incoming D hs B w).2.1,
    fun w z hz => ((P.incoming D hs B w).2.2 z hz).1,fun w s hs' => ?_,
    fun w z hz => P.inverse D hs B w hz,P.formula D hs B,fun x hx w => P.exterior D hs B hx w,
    P.smooth D hs B⟩
  rw [F.level w hs']
  rfl

end Curvature.Optical.InitialCap
