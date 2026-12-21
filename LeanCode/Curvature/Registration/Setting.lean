import Curvature.Registration.Setting.Basic
import Curvature.Registration.Identification
import Curvature.Registration.Graph

/-!
# Registration fields and identification on a normal segment

The cutoff radius and constant of comparison may be chosen after the
four input conditions. For each such choice there is a unique position
and linear map. The linear map agrees with the differential at the
terminal leaf. Elsewhere the identification uses a segment of isometry.

See `st:registration:reference-setting`, `st:registration:identification`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

structure Registered (d : Setting h c R) where
  choice : d.Choice
  Y : M → Target
  L : ∀ p : M, TangentSpace I p →L[ℝ] Target
  solution : Scalar.Solution h c d.Y₀ d.Y₁ choice.A d.B Y L

theorem Setting.register (d : Setting h c R) : Nonempty (Registered d) := by
  obtain ⟨a⟩ := d.choice
  obtain ⟨Y,L,hs,_⟩ := d.construct a
  exact ⟨⟨a,Y,L,hs⟩⟩

namespace Registered

variable {d : Setting h c R} (f : Registered d)

def coord := coordinates t f.Y

theorem trace (q : Leaf J t c) :
    f.Y q.val = d.Y₀ q ∧ pushedNormal I g t f.Y q.val = d.Y₁ q ∧
      mvfderiv I f.Y q.val = f.L q.val := by
  refine ⟨f.solution.value q,?_,f.solution.terminal q⟩
  rw [pushedNormal,f.solution.terminal q]
  exact f.solution.normal q

theorem terminal (x : N) : mvfderiv I f.Y (F (T,x)) = f.L (F (T,x)) := by
  rw [show F (T,x) = F (c.val,x) from by rw [d.top]]
  exact f.solution.terminal (h.slice c x)

theorem line (x : N) (u : ℝ) (hu : u ∈ Ico 0 T) :
    ∀ r ∈ Icc u T, Scalar.LineAt h.space.slab.metric.toSmoothMetric t (fun s => F (s,x))
      (fun s => f.Y (F (s,x))) (fun s => f.L (F (s,x))) f.choice.A d.B (Icc u T) r :=
  f.solution.segment x u T hu.2 ((Icc_subset_Icc_left hu.1).trans h.interval.ge)

variable {u s : ℝ} {x : N}

theorem identify_linear (hu : u < s) (hsub : Icc u s ⊆ J.carrier)
    (hi : ∀ r ∈ Ioo u s, Identification.IsometryAt I g R.G d.U₁ f.Y (F (r,x)))
    (hl : mvfderiv I f.Y (F (s,x)) = f.L (F (s,x))) :
    ∀ r ∈ Icc u s, mvfderiv I f.Y (F (r,x)) = f.L (F (r,x)) :=
  Identification.identify_linear h d.smooth R.isMetricOn d.subV d.B_eq d.B_smooth d.B_bound
    hu hsub (f.solution.segment x u s hu hsub)
    (fun _ _ => Identification.smoothAt_of_extensions f.solution.extensions _) hi hl

theorem identify_pair {Z : M → Target} (hu : u < s) (hsub : Icc u s ⊆ J.carrier)
    (hZ : ∀ r ∈ Icc u s, Identification.SmoothAt I Z (F (r,x)))
    (hi : ∀ r ∈ Ioo u s, Identification.IsometryAt I g R.G d.U₁ Z (F (r,x)))
    (hf : ∀ r ∈ Ioo u s, R.Future (Z (F (r,x))) (pushedNormal I g t Z (F (r,x))))
    (ht : ∀ r ∈ Ioo u s, tilt I g t Z R.G R.ν (F (r,x)) ≤ 5)
    (hy : Z (F (s,x)) = f.Y (F (s,x))) (hl : mvfderiv I Z (F (s,x)) = f.L (F (s,x))) :
    ∀ r ∈ Icc u s, Z (F (r,x)) = f.Y (F (r,x)) ∧ mvfderiv I Z (F (r,x)) = f.L (F (r,x)) :=
  Identification.identify_pair h d.smooth R.isMetricOn d.subV d.B_eq f.choice.A_smooth
    d.B_smooth f.choice.A_bound d.B_bound (d.fix f.choice) hu hsub
    (f.solution.segment x u s hu hsub) hZ hi
    (fun r hr => ((R.future_iff (d.subV (hi r hr).1) _).mp (hf r hr)).2.le) ht hy hl

end Registered
end Curvature.Registration
