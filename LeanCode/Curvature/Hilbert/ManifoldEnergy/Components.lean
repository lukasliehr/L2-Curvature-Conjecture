import Curvature.Hilbert.ManifoldEnergy.Chain
import Curvature.Hilbert.ManifoldEnergy.Measure

/-!
# Components of a measurable differential on a chart

For `st:hilbert-a:identification`, a fixed coordinate vector has bounded
metric length over each compact patch. The pointwise frame is only
measurable, so component convergence uses this bound and an a.e.
convergent subsequence of the original chart representatives.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)
open Sobolev (TendstoLocalL2 HasWeakDeriv axis)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Ortho hg)
    {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M)

def component (χ : OpenPartialHomeomorph M X) (i : Fin 3) (y z : X) :=
  evaluate hg U (χ.symm y) z (mfderiv I I χ.symm y (axis i))

def entries (χ : OpenPartialHomeomorph M X) (i : Fin 3) (b : M → X) (y : X) :=
  component hg U χ i y (b (χ.symm y))

theorem component_bound (χ : OpenPartialHomeomorph M X) (i : Fin 3) (y z : X) :
    ‖component hg U χ i y z‖ ≤
      Real.sqrt (Atlas.coefficients χ g y (axis i) (axis i)) * ‖z‖ := by
  rw [mul_comm]
  exact evaluate_bound hg U _ _ _

theorem component_sub (χ : OpenPartialHomeomorph M X) (i : Fin 3) (y z z' : X) :
    component hg U χ i y (z-z') = component hg U χ i y z - component hg U χ i y z' := by
  rw [component,evaluate_sub]
  rfl

theorem component_continuous (χ : OpenPartialHomeomorph M X) (i : Fin 3) (y : X) :
    Continuous (component hg U χ i y) := by
  let L : X →ₗ[ℝ] ℝ := {
    toFun := component hg U χ i y
    map_add' := by
      intro z w
      letI := hg.tangentMetric
      simp only [component,evaluate,map_add,add_apply]
    map_smul' := by
      intro c z
      letI := hg.tangentMetric
      simp only [component,evaluate,map_smul,smul_apply,RingHom.id_apply] }
  exact L.continuous_of_finiteDimensional

include hχ in
theorem component_ext {y z z' : X} (hy : y ∈ χ.target)
    (h : ∀ i, component hg U χ i y z = component hg U χ i y z') : z = z' := by
  apply evaluate_injective hg U (χ.symm y)
  ext w
  let L : X →L[ℝ] TangentSpace I (χ.symm y) := mfderiv I I χ.symm y
  have he : Function.Surjective L := by
    unfold L
    obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
    rw [χ.left_inv hp]
    exact (Atlas.differential hχ hp).symm.surjective
  obtain ⟨v,rfl⟩ := he w
  rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (v i • ·) (h i)

include hχ in
theorem entries_test (t : tests M) (i : Fin 3) {y : X} (hy : y ∈ χ.target) :
    entries hg U χ i (differential hg U t) y = fderiv ℝ (t.val ∘ χ.symm) y (axis i) := by
  have he := mfderiv_comp y ((smooth t).mdifferentiable (by simp) (χ.symm y))
    ((contMDiffAt_symm_of_mem_maximalAtlas hχ hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  rw [he,entries,component]
  exact evaluate_d hg U _ _ _

include hχ in
theorem weak_test (t : tests M) (i : Fin 3) :
    HasWeakDeriv volume ⟨χ.target,χ.open_target⟩ [axis i] (t.val ∘ χ.symm)
      (entries hg U χ i (differential hg U t)) := by
  have hs : ContDiffOn ℝ 1 (t.val ∘ χ.symm) χ.target :=
    (contMDiffOn_iff_contDiffOn.mp ((smooth t).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hχ))).of_le (by simp)
  have he := Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) (Ω := ⟨χ.target,χ.open_target⟩) hs (axis i)
  exact he.congr EventuallyEq.rfl ((ae_restrict_mem χ.open_target.measurableSet).mono
    fun _ hy => (entries_test hg U hχ t i hy).symm)

end Curvature.Hilbert.ManifoldEnergy
