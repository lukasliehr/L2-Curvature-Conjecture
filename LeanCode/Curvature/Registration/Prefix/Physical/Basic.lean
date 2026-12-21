import Curvature.Registration.Family.Physical.Vacuum
import Curvature.Geometry.IsometricPullbacks.Intrinsic

/-!
# An admissible physical prefix of fixed order

Definition 130.5 (`st:fd195-1:physical`). The window is all of the
forward interval, with the two recorded ends. Every intermediate
comparison takes a subinterval in that same development. The order
assumptions are at m alone, with pointwise finiteness in time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)
universe u v w z

-- Keep the universe of the initial datum independent of the ambient models.
set_option linter.checkUnivs false in
structure PhysicalPrefix (K v₀ T₀ η r : ℝ) (m : ℕ) where
  W : StripWindow.{u,v,w,z} K v₀
  size : η ∈ Ioc (0:ℝ) 1
  scale : W.r = r
  small : r ≤ min 1 ((η/(1+11*K))^2)
  whole : W.U = univ
  interval : W.J.carrier = Icc 0 W.b.val
  zero : W.a.val = 0
  time : W.b.val ≤ T₀
  admissible : W.dev.Admissible
  initial : W.D.P m < ⊤
  finite : ∀ s : W.J, W.dev.H s m < ⊤

namespace PhysicalPrefix
variable {K v₀ T₀ η r : ℝ} {m : ℕ}

def ofWindow {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    {d : Development D I J g t ι F}
    (h : d.PhysicalWindow K v₀ univ) (hs : d.Smooth) (ha : d.Admissible)
    {b : ℝ} (hb : b ∈ Ioc (0:ℝ) T₀) (hJ : J.carrier = Icc 0 b)
    (hη : η ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) (min 1 ((η/(1+11*K))^2)))
    (hi : D.P m < ⊤) (hf : ∀ s : J, d.H s m < ⊤) :
    PhysicalPrefix K v₀ T₀ η r m where
  W := {
    D := D
    E := E
    H := H
    M := M
    I := I
    J := J
    g := g
    t := t
    ι := ι
    F := F
    dev := d
    smooth := hs
    U := univ
    window := h
    a := ⟨0,J.zero⟩
    b := ⟨b,hJ.symm ▸ right_mem_Icc.mpr hb.1.le⟩
    left := mem_univ _
    right := mem_univ _
    lt := hb.1
    r := r
    scale := hr.1 }
  size := hη
  scale := rfl
  small := hr.2
  whole := rfl
  interval := hJ
  zero := rfl
  time := hb.2
  admissible := ha
  initial := hi
  finite := hf

variable (P : PhysicalPrefix K v₀ T₀ η r m)

theorem mem (s : P.W.J) : s ∈ P.W.U := P.whole.symm ▸ mem_univ _
theorem duration : P.W.b.val ∈ Ioc (0:ℝ) T₀ :=
  ⟨P.zero ▸ (show P.W.a.val < P.W.b.val from P.W.lt),P.time⟩

include P in
theorem nonnegative : 0 ≤ K := P.W.window.curvature.nonnegative
include P in
theorem positive : 0 < v₀ := P.W.window.curvature.positive
include P in
theorem scale_pos : 0 < r := P.scale ▸ P.W.scale
include P in
theorem scale_le : r ≤ 1 := (le_min_iff.mp P.small).1
include P in
theorem time_pos : 0 < T₀ := P.duration.1.trans_le P.time
include P in
theorem eta_pos : 0 < η := P.size.1

def intervalWindow (a b : P.W.J) (hab : a < b) : StripWindow K v₀ :=
  { P.W with a, b, left := P.mem a, right := P.mem b, lt := hab }

theorem intervalWindow_scale (a b : P.W.J) (hab : a < b) :
    (P.intervalWindow a b hab).r = r := P.scale

theorem intervalWindow_length (a b : P.W.J) (hab : a < b) :
    (P.intervalWindow a b hab).d = (b.val-a.val)/r :=
  congrArg ((b.val-a.val)/·) P.scale

theorem intervalWindow_short (a b : P.W.J) (hab : a < b) {c : ℝ}
    (ht : b.val-a.val ≤ c*r) : (P.intervalWindow a b hab).d ≤ c := by
  rw [P.intervalWindow_length]
  exact (div_le_iff₀ P.scale_pos).mpr ht

end PhysicalPrefix
end Curvature.Registration
