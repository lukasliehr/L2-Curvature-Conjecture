import Curvature.Green.Weak
import Curvature.Green.Energy.Basic

/-!
# Every energy function belongs to local H¹

The manifold energy graph already yields the weak tests in every
chart. Localizing to an arbitrary open set retains these tests and
supplies local square integrability of both representatives.

See `st:green:conventions`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.Energy

open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ}
    {h : SobolevBound hg S} {O : Set M}

theorem hasH1Loc_of_ae (u : Space h) {f : M → ℝ} (he : ⇑u.value =ᵐ[volumeMeasure hg] f)
    (ho : IsOpen O) : HasH1Loc hg O f (covector u) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  have hv : LocalLp (volumeMeasure hg) O 2 f :=
    (LocalLp.of_memLp ((Lp.memLp u.value).ae_eq he)).mono_exponent (by norm_num)
  have hq : CovectorLocalLp hg O 2 (covector u) :=
    ⟨LocalLp.of_memLp (differential_mem u),fun _ hχ _ i =>
      (weak_differential u he hχ i).target.aestronglyMeasurable⟩
  exact ⟨⟨ho,hv.mono_exponent (by norm_num),hq.mono_exponent (by norm_num),
    fun _ hχ _ => weak_differential u he hχ⟩,hv,hq⟩

theorem hasH1Loc (u : Space h) (ho : IsOpen O) : HasH1Loc hg O (⇑u.value) (covector u) :=
  hasH1Loc_of_ae u EventuallyEq.rfl ho

theorem h1Loc (u : Space h) (ho : IsOpen O) : H1Loc hg O (⇑u.value) :=
  ⟨_,hasH1Loc u ho⟩

theorem differential_unique (u : Space h) {q : Covector M}
    (hq : WeakDifferential hg O (⇑u.value) q) :
    ∀ᵐ x ∂(volumeMeasure hg).restrict O, q x = covector u x :=
  hq.unique (hasH1Loc u hq.isOpen).toWeakDifferential

end Curvature.Green.Energy
