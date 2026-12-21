import Curvature.Registration.SmallGraph.Bounds.Causal
import Curvature.Registration.SmallGraph.Continuation.Basic
import Curvature.Registration.SmallGraph.LineEstimates
import Curvature.Registration.SmallGraph.Acceleration.Transport
import Curvature.Registration.Setting
import Curvature.Registration.Crossing.Closure.Tensor

/-!
# Model estimates at points of a registered branch

The block form and the inverse bound refer to the reference chart,
while the lapse and acceleration are hypotheses on the physical slab.
The additional margins are predicates in the physical manifold.

See `st:fe001-1:graphs`.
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

namespace SmallGraph

open Sobolev (axis)

variable {d : Setting h c R} {f : Registered d} {a B A ε b : ℝ} {pstar : X → M}
    {ψ : Model → M} {η : Model → ℝ}

def margin (f : Registered d) (a : ℝ) : Set M :=
  {p | ‖pushedNormal I g t f.Y p - axis 0‖ ≤ 1/100 ∧ |f.Y p 0| ≤ a/2}

def strict (f : Registered d) (a : ℝ) : Set M :=
  {p | ‖pushedNormal I g t f.Y p - axis 0‖ < 1/100 ∧ |f.Y p 0| < a/2}

theorem strict_open (f : Registered d) (a : ℝ) : IsOpen (strict f a) := by
  have hc := (h.pushedNormal_continuous f.solution.smooth).sub continuous_const
    (g := fun _ => axis 0)
  have he := (EuclideanSpace.proj (0:Fin 4) : Target →L[ℝ] ℝ).continuous.comp
    f.solution.smooth.continuous
  exact (isOpen_lt hc.norm continuous_const).inter (isOpen_lt he.abs continuous_const)

theorem strict_subset : strict f a ⊆ margin f a := fun _ hp => ⟨hp.1.le,hp.2.le⟩

/-- Conditions used after the terminal identification is fixed. -/
structure Control (f : Registered d) (a ε A B : ℝ) (pstar : X → M) : Prop where
  height : 0 < a
  error : 0 < ε
  acc : 0 ≤ A
  one : 1 ≤ B
  short : T ≤ delta a ε A B
  lapse : ∀ p : M, Curvature.lapse I g t p ≤ 1
  bounded : ∀ p : M, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ A
  metric : ∀ y ∈ R.V, ‖R.G y‖ ≤ 8
  inverse : ∀ y ∈ R.V, ‖(R.G y).inverse‖ ≤ 8
  entries : ∀ y ∈ R.V, entryLength (fderiv ℝ R.G y) ≤ B
  base : ∀ y ∈ R.V, Einstein.point 0 (Einstein.spacePart y) ∈ R.V
  close : ∀ y ∈ R.V, ‖R.G y - R.G (Einstein.point 0 (Einstein.spacePart y))‖ ≤ 1/100
  row : ∀ y ∈ R.V, y 0 = 0 → ∀ w, R.G y (axis 0) w = -w 0
  lower : ∀ y ∈ R.V, y 0 = 0 → ∀ w : Target, w 0 = 0 → ‖w‖ ^ 2 / 4 ≤ R.G y w w
  inner : ∀ y : Target, |y 0| ≤ a/2 → ‖Einstein.spacePart y‖ ≤ 4 → y ∈ d.Q₁
  top : ∀ x : X, ‖x‖ < 4 → f.Y (pstar x) 0 = 0 ∧ pushedNormal I g t f.Y (pstar x) = axis 0

namespace Control

variable (ctrl : Control f a ε A B pstar) {p : M}
    (hi : R1At I g t f.Y R.G R.ν d.U₁ p) (hp : p ∈ margin f a)

include ctrl

theorem radius_pos : 0 < radius 4 5 T 0 :=
  (show (0:ℝ) < 3 by norm_num).trans
    (delta_estimates ctrl.height ctrl.error ctrl.acc ctrl.one h.lt.le ctrl.short).1

include hi hp

theorem orthogonal {w : Target} (hw : R.G (f.Y p) (pushedNormal I g t f.Y p) w = 0) :
    ‖w‖^2 / 5 ≤ R.G (f.Y p) w w := by
  have hm := d.subV hi.mem
  have h₀ := ctrl.base _ hm
  exact (Bounds.orthogonal (ctrl.metric _ hm) (ctrl.row _ h₀ rfl) (ctrl.close _ hm) hp.1
    (ctrl.lower _ h₀ rfl) (R.isMetricOn.symm _ h₀) hw).2

theorem speed (v : TangentSpace I p) (hv : Causal.Future I g (normal I g t) p v) :
    ‖mvfderiv I (spatial f.Y) p v‖ ≤ 4 * mvfderiv I t p v := by
  have hm := d.subV hi.mem
  have h₀ := ctrl.base _ hm
  have hu := (hi.metric (normal I g t p) (normal I g t p)).symm.trans (h.space.slab.unit p)
  have hc := (hi.metric v v).symm.trans_le hv.causal
  have hd := (hi.metric (normal I g t p) v).symm.trans_lt hv.directed
  have hh := Bounds.speed (ctrl.metric _ hm) (ctrl.row _ h₀ rfl) (ctrl.close _ hm) hp.1
    (ctrl.lower _ h₀ rfl) (R.isMetricOn.symm _ h₀) (R.isMetricOn.symm _ hm) hu hc hd.le
  rw [spatial_deriv f.solution.smooth]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [pushedNormal,← hi.metric,h.clock_normal,le_div_iff₀ (h.space.slab.lapse_pos p)]
  exact mul_le_of_le_one_right (neg_pos.mpr hv.directed).le (ctrl.lapse _)

end Control
end SmallGraph
end Curvature.Registration
