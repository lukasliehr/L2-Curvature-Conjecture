import Curvature.Coulomb.Setting.Fields

/-!
# Smooth fields and the classical covariant derivative

For `st:coulomb-restart:setting`. The values lie in a fixed space, so the output
connection is the ordinary derivative. A smooth field has its classical covariant
derivative as weak derivative.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Sobolev (HasWeakDeriv axis)
open Atlas (coefficients constantField)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}

omit [IsManifold I ∞ M] in
private theorem regular {x : M} {σ : ∀ q, Bundle.Trivial M V q}
    (h : MDifferentiableAt I ((I).prod 𝓘(ℝ, V)) (T% σ) x) :
    MDifferentiableAt I 𝓘(ℝ, V) (fun y => σ y) x := by
  rw [mdifferentiableAt_section] at h
  exact h

/-- The ordinary derivative of functions with values in `V`. -/
def flat (M V : Type*) [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    CovariantDerivative I V (Bundle.Trivial M V) where
  toFun σ := mvfderiv I (fun x => σ x)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro σ τ x hσ hτ _
      exact mvfderiv_add (regular hσ) (regular hτ)
    · intro σ a x hσ ha _
      exact mvfderiv_smul ha (regular hσ)

theorem flat_smooth : Current.SmoothConnection (flat M V) := by
  intro U ho
  constructor
  intro σ hσ x hx
  have h : ContMDiffAt I 𝓘(ℝ, V) ((∞ : ℕ∞ω) + 1) (fun q => σ q) x := by
    have hh := hσ.contMDiffAt (ho.mem_nhds hx)
    rw [contMDiffAt_section] at hh
    exact hh
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, (h.mfderiv_const (m := ∞) le_rfl).congr_of_eventuallyEq ?_⟩
  refine Eventually.of_forall fun y => ?_
  ext v
  simp [inTangentCoordinates,ContinuousLinearMap.inCoordinates]
  rfl

/-- Smooth fields, tested on smooth local vector fields. -/
structure Smooth (U : Field M V i) : Prop where
  regular : Sequence.Bundle.Regular V ∞ univ U

theorem smooth_function {v : M → V} : Smooth (function v) ↔ ContMDiff I 𝓘(ℝ, V) ∞ v := by
  have h : Smooth (function v) ↔ Sequence.Bundle.Regular V ∞ univ (function v) :=
    ⟨fun h => h.regular,fun h => ⟨h⟩⟩
  rw [h,Sequence.Bundle.regular_scalar isOpen_univ,contMDiffOn_univ]
  exact forall_congr' fun x => contMDiffAt_section x

variable {U : Field M V i} {g : BilinearField I M}

theorem Smooth.entries (hU : Smooth U) {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas I ∞ M) (J : Fin i → Fin 3) :
    ContDiffOn ℝ ∞ (entry χ U J) χ.target := by
  have h := hU.regular χ.source (subset_univ _) χ.open_source
    (fun j => constantField χ (axes (J j))) fun j => Atlas.constantField_smooth hχ _
  have h' : ContMDiffOn I 𝓘(ℝ, V) ∞ (fun p => U p fun j => constantField χ (axes (J j)) p)
      χ.source := fun p hp => by
    have hh := h.contMDiffAt (χ.open_source.mem_nhds hp)
    rw [contMDiffAt_section] at hh
    exact hh.contMDiffWithinAt
  exact contMDiffOn_iff_contDiffOn.mp
    (h'.comp (contMDiffOn_symm_of_mem_maximalAtlas hχ) fun y hy => χ.map_target hy)

open Classical in
/-- The classical covariant derivative of a smooth field, with the new slot first. -/
def cov (hg : SmoothMetric I g) (U : Field M V i) : Field M V (i + 1) :=
  if h : Smooth U then Sequence.Bundle.derivative hg (flat M V) h.regular isOpen_univ else 0

theorem Smooth.cov_eq (hg : SmoothMetric I g) (hU : Smooth U) :
    cov hg U = Sequence.Bundle.derivative hg (flat M V) hU.regular isOpen_univ := dif_pos hU

theorem Smooth.derivative (hg : SmoothMetric I g) (hU : Smooth U) : Smooth (cov hg U) := by
  rw [hU.cov_eq]
  exact ⟨Sequence.Bundle.derivative_regular hg _ hU.regular isOpen_univ flat_smooth⟩

/-- The slot formula for the classical derivative in a chart. -/
theorem Smooth.entry_cov (hg : SmoothMetric I g) (hU : Smooth U) {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas I ∞ M) (a : Fin 3) (J : Fin i → Fin 3) {y : X} (hy : y ∈ χ.target) :
    entry χ (cov hg U) (Fin.cons a J) y + slots g χ U a J y =
      fderiv ℝ (entry χ U J) y (axis a) := by
  have h := Sequence.Bundle.derivative_components hg (flat M V) hU.regular isOpen_univ
    (mem_univ (χ.symm y)) hχ (χ.map_target hy) axes a J
  rw [← hU.cov_eq hg,χ.right_inv hy] at h
  refine (congrArg (· + slots g χ U a J y) h).trans ((sub_add_cancel _ _).trans ?_)
  let σ : M → V := fun p => U p fun j => constantField χ (axes (J j)) p
  change mvfderiv I σ (χ.symm y) (constantField χ (axes a) (χ.symm y)) =
    fderiv ℝ (σ ∘ χ.symm) y (axis a)
  have hs : ContMDiffAt I 𝓘(ℝ, V) ∞ σ (χ.symm y) := by
    have hh := (hU.regular χ.source (subset_univ _) χ.open_source
      (fun j => constantField χ (axes (J j))) fun j =>
        Atlas.constantField_smooth hχ _).contMDiffAt (χ.open_source.mem_nhds (χ.map_target hy))
    rw [contMDiffAt_section] at hh
    exact hh
  have he := mfderiv_comp y (hs.mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hχ hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  rw [he,constantField_symm hχ hy]
  simp only [axes,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rfl

/-- The classical derivative is local. -/
theorem Smooth.cov_zero (hg : SmoothMetric I g) (hU : Smooth U) {x : M}
    (h : ∀ᶠ q in 𝓝 x, U q = 0) : cov hg U x = 0 := by
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hx : x ∈ χ.source := mem_chart_source X x
  have hy : χ x ∈ χ.target := χ.map_source hx
  have he : ∀ᶠ y in 𝓝 (χ x), U (χ.symm y) = 0 := by
    have hc := (χ.symm.continuousAt hy).tendsto
    rw [χ.left_inv hx] at hc
    exact hc.eventually h
  have hh : cov hg U (χ.symm (χ x)) = (0 : Field M V (i + 1)) (χ.symm (χ x)) := by
    refine entry_ext hχ hy fun J => ?_
    have hc := hU.entry_cov hg hχ (J 0) (Fin.tail J) hy
    have h₁ : entry χ U (Fin.tail J) =ᶠ[𝓝 (χ x)] fun _ => 0 := by
      filter_upwards [he] with y hy'
      rw [entry,hy']
      rfl
    have h₂ : slots g χ U (J 0) (Fin.tail J) (χ x) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
        rw [entry,he.self_of_nhds]
        exact smul_zero _
    rw [h₁.fderiv_eq,fderiv_fun_const,h₂,add_zero,Fin.cons_self_tail] at hc
    exact hc
  rwa [χ.left_inv hx] at hh

/-- The classical derivative is the weak one. -/
theorem Smooth.weak (hg : SmoothMetric I g) (hU : Smooth U) : WeakCov g U (cov hg U) := by
  intro χ hχ a J
  have h := Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) (Ω := ⟨χ.target,χ.open_target⟩)
    ((hU.entries hχ J).of_le (by simp)) (axis a)
  exact h.congr EventuallyEq.rfl ((ae_restrict_mem χ.open_target.measurableSet).mono
    fun y hy => (hU.entry_cov hg hχ a J hy).symm)

end Curvature.Coulomb
