import Curvature.Coulomb.Setting
import Curvature.LowReference.CrossingCoefficients
import Curvature.Terminal.WindowSize

/-!
# Coefficient bounds on a reference window

Definition `st:fd198-2:coefficient-window`. The window `[s,u]` lies in the normal product of a
smooth admissible normalized maximal development of initial coordinate data, and the leaf fields are
pulled back by `Y_t = X_t ∘ x⁻¹`. The record adds the slice hypotheses (S), (K), (E) on every leaf
and a bound of the geometric window size to the Cartesian coefficient data for crossing.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Coulomb (IsExhausted IsRicci IsSobolev)
open Coulomb.Window (BoundedPath SobolevPath)
open Harmonic (X)
open LowReference (CrossingCoefficients boundedPath_orders chart_fields sobolevPath_orders)
open MetricWeights (Comparable)
open Sobolev (classicalGradient)
open Temporal (Leaf inclusion)

local notation "S₃" => 𝓘(ℝ,X)

universe u

/-- The six numerical constants of a coefficient record. -/
structure WindowConstants where
  Λ : ℝ
  C_S : ℝ
  K : ℝ
  C_A : ℝ
  ν : ℝ
  H : ℝ
  one_le : 1 ≤ Λ
  one_le_S : 1 ≤ C_S
  one_le_K : 1 ≤ K
  one_le_A : 1 ≤ C_A
  lower : ν ∈ Ioc (0:ℝ) 1
  nonneg : 0 ≤ H

section Record

variable {D : MaximalData.{u}} {Λ₀ : ℝ} (C : InitialCoordinates D Λ₀) {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    (d : Development D I J h t ι F)

/-- **Definition** `st:fd198-2:coefficient-window`. A coefficient record on the window `[s,u]` of
the normal product in the coordinates x, with the constants c. The comparison, the lapse bounds,
the norm paths and the tails are those of `CrossingCoefficients`. -/
structure CoefficientWindow (s u : ℝ) (c : WindowConstants) : Prop extends
    CrossingCoefficients d C.x s u c.Λ c.ν where
  sobolev : ∀ r : J, r.val ∈ Icc s u → IsSobolev (d.datum r).metric c.C_S
  ricci : ∀ r : J, r.val ∈ Icc s u → IsRicci (d.datum r).metric c.K
  exhausted : ∀ r : J, r.val ∈ Icc s u → IsExhausted (d.datum r).metric c.C_A
  size : ∀ r : J, r.val ∈ Icc s u → d.geometricSize r ≤ ENNReal.ofReal c.H

variable {C d} {s u : ℝ} {c : WindowConstants}

/-- The record restricts to every compact subinterval of positive length, with the same constants
and the restricted norm paths. -/
theorem CoefficientWindow.restrict {s' u' : ℝ} (W : CoefficientWindow C d s u c) (h' : s' < u')
    (hs : Icc s' u' ⊆ Icc s u) : CoefficientWindow C d s' u' c where
  toCrossingCoefficients := W.toCrossingCoefficients.shorten h' hs
  sobolev r hr := W.sobolev r (hs hr)
  ricci r hr := W.ricci r (hs hr)
  exhausted r hr := W.exhausted r (hs hr)
  size r hr := W.size r (hs hr)

/-- The two uniform tails of item (4) are equivalent to the tail of their sum. -/
theorem tail_iff {g : ℝ → BilinearField 𝓘(ℝ,X) X} :
    Tendsto (fun R : ℝ => ⨆ t ∈ Icc s u,
      eLpNorm (fun z => components (g t) z - 1) ⊤ (volume.restrict {z : X | R < ‖z‖}) +
        eLpNorm (classicalGradient (components (g t))) 3 (volume.restrict {z : X | R < ‖z‖}))
      atTop (𝓝 0) ↔
    Tendsto (fun R : ℝ => ⨆ t ∈ Icc s u,
      eLpNorm (fun z => components (g t) z - 1) ⊤ (volume.restrict {z : X | R < ‖z‖}))
      atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => ⨆ t ∈ Icc s u,
      eLpNorm (classicalGradient (components (g t))) 3 (volume.restrict {z : X | R < ‖z‖}))
      atTop (𝓝 0) := by
  constructor
  · intro h
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
        fun _ => iSup₂_mono fun _ _ => le_self_add,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
        fun _ => iSup₂_mono fun _ _ => le_add_self⟩
  · rintro ⟨h₁,h₂⟩
    have h := h₁.add h₂
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun _ => iSup₂_le fun r hr => add_le_add
        (le_iSup₂ (f := fun t (_ : t ∈ Icc s u) => eLpNorm (fun z => components (g t) z - 1) ⊤ _)
          r hr)
        (le_iSup₂ (f := fun t (_ : t ∈ Icc s u) =>
          eLpNorm (classicalGradient (components (g t))) 3 _) r hr)

section Written

local notation "G" => fun v => components (LowReference.chartMetric d C.x v)
local notation "N" => LowReference.chartLapse I h t F C.x
local notation "K₃" => fun v => components (LowReference.chartSecond d C.x v)

variable (C d) in
/-- The record written out for the pulled back leaf fields `g(r) = Y_r^* g_r`, `k(r) = Y_r^* k_r`
and `n(r) = n ∘ Y_r` with `Y_r = X_r ∘ x⁻¹`. The norm paths have every finite order in time and
space. -/
theorem coefficientWindow_iff :
    CoefficientWindow C d s u c ↔ (d.Smooth ∧ d.Admissible ∧ s < u ∧ Icc s u ⊆ J.carrier) ∧
      (∀ r : J, r.val ∈ Icc s u →
        Comparable (inducedField S₃ S₃ (C.leafMap d r)
          (inducedField S₃ I (inclusion J.toDomain t r) h)) c.Λ ∧
        ∀ z, lapse I h t (C.leafMap d r z).val ∈ Icc c.ν 1) ∧
      (∀ m r : ℕ, BoundedPath s u r m G ∧ BoundedPath s u r m (fun v z => (G v z)⁻¹) ∧
        BoundedPath s u r m N ∧ BoundedPath s u r m (fun v z => (N v z)⁻¹) ∧
        SobolevPath s u r m (fun v => classicalGradient (G v)) ∧
        SobolevPath s u r m (fun v => classicalGradient (N v)) ∧ SobolevPath s u r m K₃) ∧
      (∀ r : J, r.val ∈ Icc s u → IsSobolev (d.datum r).metric c.C_S ∧
        IsRicci (d.datum r).metric c.K ∧ IsExhausted (d.datum r).metric c.C_A ∧
        d.geometricSize r ≤ ENNReal.ofReal c.H) ∧
      Tendsto (fun R : ℝ => ⨆ v ∈ Icc s u, eLpNorm (fun z => G v z - 1) ⊤
        (volume.restrict {z : X | R < ‖z‖})) atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ => ⨆ v ∈ Icc s u, eLpNorm (classicalGradient (G v)) 3
        (volume.restrict {z : X | R < ‖z‖})) atTop (𝓝 0) := by
  constructor
  · intro W
    refine ⟨⟨W.smooth,W.admissible,W.lt,W.subset⟩,fun r hr => ⟨?_,fun z => W.lapse r hr z⟩,
      fun m r => ⟨?_,?_,?_,?_,?_,?_,?_⟩,
      fun r hr => ⟨W.sobolev r hr,W.ricci r hr,W.exhausted r hr,W.size r hr⟩,tail_iff.mp W.tail⟩
    · have h := W.comparable r hr
      rwa [(chart_fields d C.x r).1] at h
    · exact (boundedPath_orders W.lt).mp (W.bounded_metric m) r
    · exact (boundedPath_orders W.lt).mp (W.bounded_inverse m) r
    · exact (boundedPath_orders W.lt).mp (W.bounded_lapse m) r
    · exact (boundedPath_orders W.lt).mp (W.bounded_reciprocal m) r
    · exact (sobolevPath_orders W.lt).mp (W.metric_path m) r
    · exact (sobolevPath_orders W.lt).mp (W.lapse_path m) r
    · exact (sobolevPath_orders W.lt).mp (W.second_path m) r
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆,h₇,h₈⟩
    exact {
      one_le := c.one_le
      lower := c.lower
      comparable := fun v hv => by
        rw [(chart_fields d C.x ⟨v,h₄ hv⟩).1]
        exact (h₅ ⟨v,h₄ hv⟩ hv).1
      lapse := fun v hv => (h₅ ⟨v,h₄ hv⟩ hv).2
      bounded_metric := fun m => (boundedPath_orders h₃).mpr fun r => (h₆ m r).1
      bounded_inverse := fun m => (boundedPath_orders h₃).mpr fun r => (h₆ m r).2.1
      bounded_lapse := fun m => (boundedPath_orders h₃).mpr fun r => (h₆ m r).2.2.1
      bounded_reciprocal := fun m => (boundedPath_orders h₃).mpr fun r => (h₆ m r).2.2.2.1
      metric_path := fun m => (sobolevPath_orders h₃).mpr fun r => (h₆ m r).2.2.2.2.1
      lapse_path := fun m => (sobolevPath_orders h₃).mpr fun r => (h₆ m r).2.2.2.2.2.1
      second_path := fun m => (sobolevPath_orders h₃).mpr fun r => (h₆ m r).2.2.2.2.2.2
      tail := tail_iff.mpr h₈
      smooth := h₁
      admissible := h₂
      lt := h₃
      subset := h₄
      sobolev := fun r hr => (h₇ r hr).1
      ricci := fun r hr => (h₇ r hr).2.1
      exhausted := fun r hr => (h₇ r hr).2.2.1
      size := fun r hr => (h₇ r hr).2.2.2 }

end Written
end Record
end Curvature.Terminal
