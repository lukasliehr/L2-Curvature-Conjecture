import Curvature.Coulomb.Setting.Spaces
import Curvature.Coulomb.Setting.Values
import Curvature.Harmonic.Chart
import Curvature.Harmonic.CompactBalls
import Curvature.Hilbert.ManifoldEnergy

/-!
# Slices and the hypotheses (S), (K), (E)

Definition `st:coulomb-restart:setting`. A slice is a connected Riemannian three-manifold
which is complete for its length metric. The three hypotheses are separate predicates.
Fields, weak derivatives, norms and spaces are in the submodules.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound)
open CoordinateDensity (differentialLength)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : BilinearField I M} (hg : IsRiemannian I g)

/-- The square sum of the differential in an orthonormal tangent basis. -/
theorem length_differential_frame {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M}
    {b : Basis ι ℝ (TangentSpace I p)} (hb : Observer.OrthoFrame (g p).toBilinForm b)
    (v : M → V) : length hg (differential v) p = √(∑ a, ‖mvfderiv I v p (b a)‖ ^ 2) := by
  change Sequence.Bundle.length hg (differential v) p = _
  rw [← Real.sqrt_sq (Sequence.Bundle.length_nonneg hg (differential v) p),
    Sequence.Bundle.length_sq hg hb]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun a => rfl

/-- The length of a real differential, from the inverse metric. -/
theorem length_differential (f : M → ℝ) :
    length hg (differential f) = differentialLength g f := by
  funext p
  obtain ⟨b,hb⟩ := hg.exists_ortho p
  rw [length_differential_frame hg hb,CoordinateDensity.differentialLength_frame hg hb]

/-- The length of the differential is the length of the gradient. -/
theorem length_gradient (f : M → ℝ) (p : M) :
    length hg (differential f) p = √(g p (gradient I g f p) (gradient I g f p)) := by
  rw [length_differential,CoordinateDensity.differentialLength_real,
    hg.toSmoothMetric.gradient_pairing]
  rfl

/-- A complete connected Riemannian three-manifold. -/
structure IsSlice : Prop where
  connected : ConnectedSpace M
  complete : hg.LengthComplete

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- Hypothesis (S). -/
def IsSobolev (C : ℝ) : Prop := SobolevBound hg C

/-- Hypothesis (S) for the length of the differential, in extended norms. -/
theorem isSobolev_iff {C : ℝ} (hC : 0 ≤ C) : IsSobolev hg C ↔ ∀ v : Tests M ℝ,
    eLpNorm v.val 6 (volumeMeasure hg) ≤
      ENNReal.ofReal C * eLpNorm (length hg (differential v.val)) 2 (volumeMeasure hg) := by
  have hf (v : Tests M ℝ) : eLpNorm v.val 6 (volumeMeasure hg) ≠ ⊤ ∧
      eLpNorm (length hg (differential v.val)) 2 (volumeMeasure hg) ≠ ⊤ :=
    ⟨(test_mem hg v).value.2.ne,(test_mem hg v).differential.finite.ne⟩
  have he (v : M → ℝ) : (fun x => √(g x (gradient I g v x) (gradient I g v x))) =
      length hg (differential v) := funext fun x => (length_gradient hg v x).symm
  constructor
  · intro h v
    have h' := h.2 ⟨v.val,v.property⟩
    rw [he] at h'
    rw [← ENNReal.ofReal_toReal (hf v).1,← ENNReal.ofReal_toReal (hf v).2,
      ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal h'
  · intro h
    refine ⟨hC,fun t => ?_⟩
    have h' := h ⟨t.val,t.property⟩
    rw [he,← ENNReal.toReal_ofReal hC,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf ⟨t.val,t.property⟩).2) h'

/-- Hypothesis (K). -/
def IsRicci (K : ℝ) : Prop := Harmonic.ricciSize hg univ ≤ ENNReal.ofReal K

/-- Nested compact sets and cutoffs, indexed by the real numbers `R ≥ 1`. -/
structure Exhaustion (C : ℝ) where
  K : ℝ → Set M
  χ : ℝ → M → ℝ
  compact : ∀ R, 1 ≤ R → IsCompact (K R)
  nested : ∀ R S, 1 ≤ R → R ≤ S → K R ⊆ K S
  cover : ⋃ R ∈ Ici (1:ℝ), K R = univ
  smooth : ∀ R, 1 ≤ R → χ R ∈ Tests M ℝ
  range : ∀ R, 1 ≤ R → ∀ x, χ R x ∈ Icc (0:ℝ) 1
  one : ∀ R, 1 ≤ R → ∀ x ∈ K R, χ R x = 1
  sup : ∀ R, 1 ≤ R → eLpNorm (length hg (differential (χ R))) ⊤ (volumeMeasure hg) ≤
    ENNReal.ofReal (C / R)
  three : ∀ R, 1 ≤ R → eLpNorm (length hg (differential (χ R))) 3 (volumeMeasure hg) ≤
    ENNReal.ofReal C
  support : ∀ R, 1 ≤ R → closure {x | mvfderiv I (χ R) x ≠ 0} ⊆ (K R)ᶜ

/-- Hypothesis (E). -/
def IsExhausted (C : ℝ) : Prop := Nonempty (Exhaustion hg C)

end Curvature.Coulomb
