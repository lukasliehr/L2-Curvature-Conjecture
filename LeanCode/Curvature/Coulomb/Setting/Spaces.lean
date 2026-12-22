import Curvature.Coulomb.Setting.Lengths
import Curvature.Measure.CoordinateDensity.Differential
import Curvature.Weighted.ExteriorCutoff.Size

/-!
# Weak divergence and the spaces on a slice

For `st:coulomb-restart:setting`. The predicates refer to chosen representatives. By
uniqueness of weak derivatives they depend only on the classes. `IsX` is the closure of
the compactly supported smooth functions for the sum of the three norms.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)

section Differential

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The differential of a function, as an external one-form. -/
def differential (v : M → V) : Field M V 1 := fun p =>
  MultilinearMap.ofSubsingleton ℝ (TangentSpace I p) V (0 : Fin 1) (mvfderiv I v p).toLinearMap

theorem differential_apply (v : M → V) (p : M) (w : Fin 1 → TangentSpace I p) :
    differential v p w = mvfderiv I v p (w 0) := rfl

/-- Smooth functions with compact support. -/
def Tests (M V : Type*) [TopologicalSpace M] [ChartedSpace X M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Submodule ℝ (M → V) where
  carrier := {v | ContMDiff I 𝓘(ℝ, V) ∞ v ∧ HasCompactSupport v}
  zero_mem' := ⟨contMDiff_const,HasCompactSupport.zero⟩
  add_mem' h h' := ⟨h.1.add h'.1,h.2.add h'.2⟩
  smul_mem' c _ h := ⟨(contDiff_const_smul c).contMDiff.comp h.1,
    h.2.comp_left (g := fun z => c • z) (smul_zero c)⟩

theorem Tests.smooth (φ : Tests M V) : ContMDiff I 𝓘(ℝ, V) ∞ φ.val := φ.property.1

theorem Tests.compact (φ : Tests M V) : HasCompactSupport φ.val := φ.property.2

variable [IsManifold I ∞ M]

theorem differential_eq {g : BilinearField I M} (hg : SmoothMetric I g) {v : M → V}
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) : cov hg (function v) = differential v := by
  have hs := smooth_function.mpr hv
  have hv' : ContMDiffOn I ((I).prod 𝓘(ℝ, V)) ∞
      (T% (fun x => v x : ∀ x, Bundle.Trivial M V x)) univ :=
    (Sequence.Bundle.regular_scalar isOpen_univ).mp hs.regular
  rw [hs.cov_eq]
  funext p
  ext w
  rw [show w = ![w 0] from funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl]
  exact Sequence.Bundle.derivative_scalar hg (flat M V) isOpen_univ (mem_univ p) hv' (w 0)

end Differential

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : IsRiemannian I g)

/-- External one-forms in `H¹_ext`, together with their weak covariant derivative. -/
structure IsH1 (F : Field M V 1) (G : Field M V 2) : Prop where
  value : Mem hg 2 F
  derivative : Mem hg 2 G
  weak : WeakCov g F G

def normH1 (F : Field M V 1) (G : Field M V 2) : ℝ := size hg 2 F + size hg 2 G

/-- The divergence of a locally square-integrable one-form, as a distribution. -/
def divergence (F : Field M V 1) (w : Tests M V) : ℝ :=
  -∫ x, pair hg F (differential w.val) x ∂volumeMeasure hg

/-- The weak equation `div F = f` for a locally integrable `f`. -/
def HasDivergence (F : Field M V 1) (f : M → V) : Prop :=
  ∀ w : Tests M V, divergence hg F w = ∫ x, ⟪f x,w.val x⟫ ∂volumeMeasure hg

/-- The trace of the covariant derivative of a one-form. -/
def traceForm (G : Field M V 2) (x : M) : V := Sequence.Bundle.trace hg G x Fin.elim0

/-- The Laplacian on smooth functions. -/
def laplacian (v : M → V) : M → V := traceForm hg (cov hg.toSmoothMetric (differential v))

/-- The space `Y`. The second and third entries are the weak differential and Hessian. -/
structure IsY (v : M → V) (w : Field M V 1) (h : Field M V 2) : Prop where
  value : MemLp v 6 (volumeMeasure hg)
  regular : LocalSobolev 2 (function v)
  differential : Mem hg 2 w
  hessian : Mem hg 2 h
  weak : WeakCov g (function v) w
  weak_second : WeakCov g w h

/-- The space `X`, the closure of the tests in `Y`. -/
structure IsX (v : M → V) (w : Field M V 1) (h : Field M V 2) : Prop extends IsY hg v w h where
  approx : ∃ φ : ℕ → Tests M V, Tendsto (fun n =>
    eLpNorm (v - (φ n).val) 6 (volumeMeasure hg) +
      eLpNorm (length hg (w - Coulomb.differential (φ n).val)) 2 (volumeMeasure hg) +
      eLpNorm (length hg (h - cov hg.toSmoothMetric (Coulomb.differential (φ n).val))) 2
        (volumeMeasure hg)) atTop (𝓝 0)

def normX (w : Field M V 1) (h : Field M V 2) : ℝ := size hg 2 w + size hg 2 h

/-- The tests belong to `X`, with their classical derivatives. -/
theorem test_mem [T2Space M] (φ : Tests M V) :
    IsX hg φ.val (differential φ.val) (cov hg.toSmoothMetric (differential φ.val)) := by
  have hs := smooth_function.mpr (Tests.smooth φ)
  have hd : Smooth (differential φ.val) := by
    rw [← differential_eq hg.toSmoothMetric (Tests.smooth φ)]
    exact hs.derivative hg.toSmoothMetric
  have hw := hs.weak hg.toSmoothMetric
  rw [differential_eq hg.toSmoothMetric (Tests.smooth φ)] at hw
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  have hz : ∀ x ∉ tsupport φ.val, differential φ.val x = 0 := fun x hx => by
    have he := notMem_tsupport_iff_eventuallyEq.mp hx
    have hz' : mvfderiv I φ.val x = 0 :=
      (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, V))).trans (mvfderiv_const («I» := I) (0 : V))
    ext v
    rw [differential_apply,hz']
    rfl
  have hz₂ : ∀ x ∉ tsupport φ.val, cov hg.toSmoothMetric (differential φ.val) x = 0 :=
    fun x hx => hd.cov_zero hg.toSmoothMetric (Filter.mem_of_superset
      ((isClosed_tsupport φ.val).isOpen_compl.mem_nhds hx) hz)
  refine ⟨⟨(Tests.smooth φ).continuous.memLp_of_hasCompactSupport (Tests.compact φ),fun χ hχ J =>
    Weighted.ExteriorCutoff.local_all (hs.entries hχ J) 2,hd.mem hg (Tests.compact φ) hz 2,
    (hd.derivative hg.toSmoothMetric).mem hg (Tests.compact φ) hz₂ 2,hw,hd.weak hg.toSmoothMetric⟩,
    fun _ => φ,?_⟩
  have h₀ (i : ℕ) : length hg (0 : Field M V i) = 0 :=
    funext fun x => (Sequence.Bundle.length_eq_zero hg _ x).mpr rfl
  simp only [sub_self,h₀,eLpNorm_zero,add_zero]
  exact tendsto_const_nhds

end Curvature.Coulomb
