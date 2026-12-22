import Curvature.Exterior.Column.Reversed.Core

/-!
# An isometric immersion on a full physical column

Step 2 of `st:fd094-1:comparison`. The open set contains every
closed vertical segment with label in the unit ball. Write the
pushed normal in the original time orientation, with a minus sign
because the model uses reflected time.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column.Reversed

open Registration
open Harmonic (X)
open Temporal (Leaf)
open SmallGraph (acceleration cylinder)
open Scalar (Target)
open Sobolev (axis)
open Einstein (point)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace TimeCut.Half M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {J : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M}
    {b : ℝ} {γ : BilinearField S X}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

structure Match (h : Physical I g J t F 0 b γ) (G : Target → Chart.Form Target) where
  W : Set M
  Y : M → Target
  isOpen : IsOpen W
  smooth : ContMDiff I D₄ ∞ Y
  ext : HasChartExtensions I D₄ Y
  inj : InjOn Y W
  into : MapsTo Y W (cylinder 1 6)
  inv : ∀ p ∈ W, (mvfderiv I Y p).IsInvertible
  metric : ∀ p ∈ W, ∀ v w, g p v w = G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p w)
  core : ∀ v ∈ Icc 0 b, ∀ x ∈ ball (0:X) 1, F (v,x) ∈ W
  strip : ∀ v ∈ Icc 0 b, ∀ x ∈ ball (0:X) 1, ‖spatial Y (F (v,x))‖ < 2
  initial : ∀ x ∈ ball (0:X) 1, Y (F (0,x)) = point 0 x
  bound : ∀ p ∈ W, ‖-(mvfderiv I Y p (normal I g t p)) - axis 0‖ ≤ 1/100
  initial_normal : ∀ x ∈ ball (0:X) 1,
    -(mvfderiv I Y (F (0,x)) (normal I g t (F (0,x)))) = axis 0

variable {h : Physical I g J t F 0 b γ} {G : Target → Chart.Form Target}

theorem of_graphs (hG : WaveHit.Model G 1) (hs : h.Smooth) (hl : ∀ p, lapse I g t p ≤ 1)
    (hg : WaveHit.graphs h G 1 labels) : Nonempty (Match h G) := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  obtain ⟨c,e,hc,hg',he,hχ⟩ := hg
  have hr (p : M) : lapse I g (h.reflection.clock t) p ≤ 1 :=
    (h.reverse_lapse p).trans_le (hl p)
  obtain ⟨U,hu⟩ := chart hG (h.reverse_smooth hs) hr hc hg' he hχ
  have core (v : ℝ) (hv : v ∈ Icc 0 b) (x : X) (hx : x ∈ ball (0:X) 1) :
      F (v,x) ∈ U.W ∧ ‖spatial U.Y (F (v,x))‖ < 2 := by
    have hh := hu (b-v) ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩ x hx
    rwa [h.reverse_labels,zero_add,sub_sub_cancel] at hh
  have h₀ : (0:ℝ) ∈ Icc 0 b := left_mem_Icc.mpr h.lt.le
  refine ⟨⟨U.W,U.Y,U.isOpen,U.smooth,U.ext,U.inj,U.into,U.inv,U.metric,
    fun v hv x hx => (core v hv x hx).1,fun v hv x hx => (core v hv x hx).2,?_,?_,?_⟩⟩
  · intro x hx
    have htop : h.reflection.labels F (b,x) = F (0,x) := by
      rw [h.reverse_labels,zero_add,sub_self]
    have hh := U.terminal x (htop.symm ▸ (core 0 h₀ x hx).1)
    rw [htop] at hh
    exact hh
  · intro p hp
    have hh := U.normal_bound hp
    rwa [pushedNormal,h.reverse_normal,map_neg] at hh
  · intro x hx
    have htop : h.reflection.clock t (F (0,x)) = b := by
      rw [h.reverse_clock,h.param.level _ (h.interval.ge h₀),zero_add,sub_zero]
    have hh := U.top_normal (core 0 h₀ x hx).1 htop
    rwa [pushedNormal,h.reverse_normal,map_neg] at hh

theorem matching {g₀ k₀ : X → Chart.Form X} (hs : h.Smooth) (hz : h.Vacuum)
    (hl : ∀ p, lapse I g t p ≤ 1) (ha : ∀ p, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ 1)
    (ht : b ≤ SmallGraph.delta 1 (1/100) 1 1)
    (C : EndModel.Cylinder 1 1 G) (hb : EndModel.Base G g₀ k₀)
    (hg : ∀ x ∈ ball (0:X) 5, ∀ u v : X, h.param.metric 0 x u v = g₀ x u v)
    (hk : ∀ x ∈ ball (0:X) 5, ∀ u v : X, h.param.second h.space 0 x u v = k₀ x u v) :
    Nonempty (Match h G) :=
  of_graphs C.model hs hl (graphs hs hz hl ha ht C hb hg hk)

end Curvature.Exterior.Column.Reversed
