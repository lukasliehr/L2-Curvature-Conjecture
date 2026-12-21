import Curvature.Heat.HermitianParts.Connection
import Curvature.Bel.Boundary.Slicing
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Scalar test sections on a lower null cut

The trivial complex line is a smooth real bundle of rank two. Its
Hilbert classes use the ordinary Borel structure on complex numbers.
-/

open Filter MeasureTheory Bundle Manifold Set
open scoped Bundle ContDiff Manifold Topology
noncomputable section

namespace Curvature.Atoms.Scalar
open Heat Hermitian

attribute [local instance] InnerProductSpace.complexToReal

local notation "E" => Bel.Boundary.Plane
local notation "I" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℝ,ℂ)

abbrev Line (M : Type*) : M → Type := Bundle.Trivial M ℂ

variable (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem riemannian : IsContMDiffRiemannianBundle I ∞ ℂ (Line M) := inferInstance

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold I ∞ M] in
theorem action : SmoothAction I ℂ (Line M) := by
  intro c z
  have h : ContMDiffAt ((I).prod C) ((I).prod C) ∞
      (id : TotalSpace ℂ (Line M) → TotalSpace ℂ (Line M)) z := contMDiffAt_id
  rw [contMDiffAt_totalSpace] at h ⊢
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  exact ⟨h.1,L.contMDiff.contMDiffAt.comp z h.2⟩

variable {M}

omit [IsManifold I ∞ M] in
theorem differentiable_iff {s : ∀ x, Line M x} {x : M} :
    MDifferentiableAt I ((I).prod C) (fun y => TotalSpace.mk' ℂ y (s y)) x ↔
      MDifferentiableAt I C (show M → ℂ from s) x := by
  rw [mdifferentiableAt_section I s]
  rfl

omit [IsManifold I ∞ M] in
theorem smooth_iff {s : ∀ x, Line M x} {x : M} :
    ContMDiffAt I ((I).prod C) ∞ (fun y => TotalSpace.mk' ℂ y (s y)) x ↔
      ContMDiffAt I C ∞ (show M → ℂ from s) x := by
  rw [contMDiffAt_section]
  rfl

omit [IsManifold I ∞ M] in
theorem tests_iff [T2Space M] (f : M → ℂ) :
    (show ∀ x, Line M x from f) ∈ (action M).tests ↔
      ContMDiff I C ∞ f ∧ HasCompactSupport f := by
  constructor
  · rintro ⟨h,K,hK,hz⟩
    exact ⟨fun x => smooth_iff.mp (h x),HasCompactSupport.intro hK hz⟩
  · rintro ⟨h,hc⟩
    exact ⟨fun x => smooth_iff.mpr (h x),tsupport f,hc,fun x hx =>
      image_eq_zero_of_notMem_tsupport hx⟩

omit [ChartedSpace E M] [IsManifold I ∞ M] in
theorem mem_iff [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (f : M → ℂ) :
    Hilbert.Sections.MemL2 ℂ μ (show ∀ x, Line M x from f) ↔
      Measurable f ∧ MemLp f 2 μ := by
  letI : MeasurableSpace (TotalSpace ℂ (Line M)) := borel _
  letI : BorelSpace (TotalSpace ℂ (Line M)) := ⟨rfl⟩
  let e := Trivial.homeomorphProd M ℂ
  constructor
  · intro h
    have hm : Measurable f := (e.continuous.measurable.comp h.1).snd
    exact ⟨hm,(memLp_norm_iff hm.aestronglyMeasurable).mp h.2⟩
  · rintro ⟨hm,hf⟩
    exact ⟨e.symm.continuous.measurable.comp (measurable_id.prodMk hm),hf.norm⟩

end Curvature.Atoms.Scalar
