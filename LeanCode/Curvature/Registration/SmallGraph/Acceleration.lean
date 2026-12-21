import Curvature.Registration.SmallGraph.Acceleration.Transport
import Curvature.Registration.SmallGraph.LineEstimates

/-!
# Acceleration estimates for one normal line in a registered graph

Step 2 of `st:fe001-1:graphs`. Coercivity on the orthogonal complement
of the pushed normal converts the intrinsic acceleration hypothesis
to the Euclidean square bound. Integration back from the terminal
point uses real time and includes both faces of the slab.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Temporal (Leaf)
open Scalar (Target)
open Identification (chart_deriv chart_value)
open NormalLapse.Product (normalCurve normalRate)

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
    (h : Physical I g J t F 0 T γ) (hs : h.Smooth)
    {Y : M → Target} {G : Target → Chart.Form Target} {V U₁ : Set Target}
    {ν : Target → Target} {W : Set M} {x : N} {U : Set ℝ} {r : ℝ}

open Sobolev (axis)

variable {A B u : ℝ}

include hs

theorem acceleration_bound {p : M} (hp : R1At I g t Y G ν U₁ p)
    (ha : Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ A)
    (hcoerce : ∀ w, G (Y p) (pushedNormal I g t Y p) w = 0 →
      ‖w‖ ^ 2 / 5 ≤ G (Y p) w w) :
    ‖mvfderiv I Y p (acceleration h p)‖ ^ 2 / 5 ≤ A ^ 2 := by
  obtain ⟨_,ho,he⟩ := acceleration_transport h hs hp
  exact (hcoerce _ ho).trans (he.trans_le (Real.sqrt_le_iff.mp ha).2)

theorem line_bounds (hG : Chart.IsMetricOn G V) (hV : U₁ ⊆ V)
    (he : HasChartExtensions I D₄ Y) (hR : R1 I g t Y G ν U₁ W)
    (hu : u ∈ Icc 0 T) (hline : ∀ s ∈ Icc u T, F (s,x) ∈ W)
    (hA : 0 ≤ A) (hn : ∀ p : M, lapse I g t p ≤ 1)
    (ha : ∀ p, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ A)
    (hclose : ∀ s ∈ Icc u T, ‖pushedNormal I g t Y (F (s,x)) - axis 0‖ ≤ 1/100)
    (hcoerce : ∀ s ∈ Icc u T, ∀ w,
      G (Y (F (s,x))) (pushedNormal I g t Y (F (s,x))) w = 0 →
        ‖w‖ ^ 2 / 5 ≤ G (Y (F (s,x))) w w)
    (hi : ∀ z ∈ V, ‖(G z).inverse‖ ≤ 8)
    (hd : ∀ z ∈ V, entryLength (fderiv ℝ G z) ≤ B)
    (h₀ : Y (F (T,x)) 0 = 0) (h₁ : pushedNormal I g t Y (F (T,x)) = axis 0) :
    ‖pushedNormal I g t Y (F (u,x)) - axis 0‖ ≤ rate A B * (T-u) ∧
      |Y (F (u,x)) 0| ≤ 2 * (T-u) := by
  have hsub : Icc u T ⊆ J.carrier := (Icc_subset_Icc_left hu.1).trans h.interval.ge
  have hp (s) (hr : s ∈ Icc u T) := hR.atPoint _ (hline s hr)
  have hz (s) (hr : s ∈ Icc u T) := hV (hp s hr).mem
  have hl (s) (hr : s ∈ Icc u T) := line_derivatives h hs hG hV he hR hsub hr (hline s hr)
  exact line_estimates (G := G) (Y := fun s => Y (F (s,x)))
    («S» := fun s => pushedNormal I g t Y (F (s,x)))
    (W := fun s => mvfderiv I Y (F (s,x)) (acceleration h (F (s,x))))
    (n := fun s => lapse I g t (F (s,x))) hu.2 hA
    (fun s _ => ⟨(h.space.slab.lapse_pos _).le,hn _⟩) hclose
    (fun s hr => acceleration_bound h hs (hp s hr) (ha _) (hcoerce s hr))
    (fun s hr => hi _ (hz s hr)) (fun s hr => hd _ (hz s hr))
    (fun s hr => (hl s hr).1) (fun s hr => (hl s hr).2.1) h₀ h₁

omit hs in
theorem registered_line_bounds
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P] {c : J} {R : Reference P}
    {d : Setting h c R} (f : Registered d)
    (hR : R1 I g t f.Y R.G R.ν d.U₁ W)
    (hu : u ∈ Icc 0 T) (hline : ∀ s ∈ Icc u T, F (s,x) ∈ W)
    (hA : 0 ≤ A) (hn : ∀ p : M, lapse I g t p ≤ 1)
    (ha : ∀ p, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ A)
    (hclose : ∀ s ∈ Icc u T, ‖pushedNormal I g t f.Y (F (s,x)) - axis 0‖ ≤ 1/100)
    (hcoerce : ∀ s ∈ Icc u T, ∀ w,
      R.G (f.Y (F (s,x))) (pushedNormal I g t f.Y (F (s,x))) w = 0 →
        ‖w‖ ^ 2 / 5 ≤ R.G (f.Y (F (s,x))) w w)
    (hi : ∀ z ∈ R.V, ‖(R.G z).inverse‖ ≤ 8)
    (hd : ∀ z ∈ R.V, entryLength (fderiv ℝ R.G z) ≤ B)
    (h₀ : f.Y (F (T,x)) 0 = 0) (h₁ : pushedNormal I g t f.Y (F (T,x)) = axis 0) :
    ‖pushedNormal I g t f.Y (F (u,x)) - axis 0‖ ≤ rate A B * (T-u) ∧
      |f.Y (F (u,x)) 0| ≤ 2 * (T-u) :=
  line_bounds h d.smooth R.isMetricOn d.subV f.solution.extensions hR hu hline hA hn ha
    hclose hcoerce hi hd h₀ h₁

end Curvature.Registration.SmallGraph
