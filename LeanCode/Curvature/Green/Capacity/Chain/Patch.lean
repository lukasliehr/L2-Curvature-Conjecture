import Curvature.Green.Capacity.Cube
import Curvature.Green.Comparison
import Curvature.Calculus.LapseEnergy.Tests

/-!
# Metric comparison on a single coordinate cube

For `st:green:chain-poincare`, use the Euclidean mean in each
chart. The scalar norm costs Λ^(3/4), the differential costs
Λ^(5/4), and the combined factor is exactly Λ².
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green.Capacity
open Harmonic (X volumeMeasure)
open Sobolev (classicalGradient)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {g : BilinearField I M} {f : M → ℝ} {χ : OpenPartialHomeomorph M X}

theorem chart_gradient (ha : χ ∈ maximalAtlas I ∞ M) (hf : ContMDiff I R 1 f)
    {x : X} (hx : x ∈ χ.target) :
    classicalGradient (f ∘ χ.symm) x = Green.entries χ (mvfderiv I f) x := by
  have he := mfderiv_comp x (hf.mdifferentiable one_ne_zero (χ.symm x))
    ((contMDiffAt_symm_of_mem_maximalAtlas ha hx).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  rw [classicalGradient,he]
  rfl

structure Patch (g : BilinearField I M) where
  chart : OpenPartialHomeomorph M X
  atlas : chart ∈ maximalAtlas I ∞ M
  shape : Cube
  sub : shape.closed ⊆ chart.target
  Λ : ℝ
  one : 1 ≤ Λ
  bound : ∀ x ∈ shape.closed, ∀ v,
    Λ⁻¹ * ‖v‖^2 ≤ Atlas.coefficients chart g x v v ∧
      Atlas.coefficients chart g x v v ≤ Λ * ‖v‖^2

namespace Patch
variable (P : Patch g)

def region := P.chart.symm '' P.shape.box
def cap := P.chart.symm '' P.shape.closed
def mean (f : M → ℝ) := P.shape.mean (f ∘ P.chart.symm)
def cost := √3 * P.shape.side * P.Λ^2

theorem positive : 0 < P.Λ := zero_lt_one.trans_le P.one

theorem cost_pos : 0 < P.cost :=
  mul_pos (mul_pos (by positivity) P.shape.pos) (pow_pos P.positive _)

theorem isOpen : IsOpen P.region :=
  P.chart.isOpen_image_symm_of_subset_target P.shape.isOpen (P.shape.subset.trans P.sub)

theorem nonempty : P.region.Nonempty := P.shape.nonempty.image _

theorem compact : IsCompact P.cap :=
  P.shape.compact.image_of_continuousOn (P.chart.continuousOn_symm.mono P.sub)

theorem subset : P.region ⊆ P.cap := image_mono P.shape.subset

theorem source : P.cap ⊆ P.chart.source :=
  image_subset_iff.mpr fun _ hx => P.chart.map_target (P.sub hx)

theorem image : P.chart '' P.region = P.shape.box :=
  P.chart.image_symm_image_of_subset_target (P.shape.subset.trans P.sub)

theorem comparison : Comparison g P.chart P.cap P.Λ := by
  refine ⟨P.source,P.one,?_⟩
  erw [cap,P.chart.image_symm_image_of_subset_target P.sub]
  exact P.bound

theorem mean_eq (f : M → ℝ) :
    P.mean f = (P.shape.side^3)⁻¹ * ∫ x in P.shape.box, f (P.chart.symm x) := by
  rw [P.shape.restrict Subset.rfl P.shape.subset]
  rfl

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (hg : IsRiemannian I g)

theorem finite : volumeMeasure hg P.region < ⊤ :=
  (measure_mono P.subset).trans_lt ((volume_properties hg).2.2.1 _ P.compact)

theorem volume_le : (volumeMeasure hg).real P.region ≤ P.Λ^(3/2:ℝ) * P.shape.side^3 := by
  have h := P.comparison.mono P.subset
  have hm := P.isOpen.measurableSet.nullMeasurableSet (μ := volumeMeasure hg)
  have he := congrArg (fun μ : Measure M => μ univ) (h.map_subset hg P.atlas)
  rw [Measure.restrict_apply_univ,Measure.map_apply_of_aemeasurable
    (Coarea.chart_symm_aemeasurable (EuclideanSpace.basisFun (Fin 3) ℝ) hg P.atlas).restrict
    MeasurableSet.univ,preimage_univ] at he
  have hh := he.symm.trans_le ((h.measure_bounds hg P.atlas hm).1 univ)
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,P.image,P.shape.volume_box,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg P.positive.le _)] at hh
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.rpow_nonneg P.positive.le _)
    (pow_nonneg P.shape.pos.le _)) hh

theorem poincare (hf : ContMDiff I R 1 f) :
    eLpNorm (fun x => f x - P.mean f) 2 ((volumeMeasure hg).restrict P.region) ≤
      ENNReal.ofReal P.cost * eLpNorm (hg.differentialNorm f) 2
        ((volumeMeasure hg).restrict P.region) := by
  have h := P.comparison.mono P.subset
  have hm := P.isOpen.measurableSet.nullMeasurableSet (μ := volumeMeasure hg)
  have h₀ := (h.scalar hg P.atlas hm (fun x => f x - P.mean f) 2).1
  have h₁ := (h.covector_l2 hg P.atlas hm (mvfderiv I f)).2
  have hD : ContDiffOn ℝ 1 (f ∘ P.chart.symm) P.chart.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas P.atlas).of_le (by simp)))
  have he := P.shape.poincare P.chart.open_target P.sub hD
  have hh : classicalGradient (f ∘ P.chart.symm) =ᵐ[P.shape.μ]
      Green.entries P.chart (mvfderiv I f) :=
    P.shape.ae_mem.mono fun _ hx => chart_gradient P.atlas hf (P.sub hx)
  rw [eLpNorm_congr_ae hh] at he
  rw [P.image,P.shape.restrict Subset.rfl P.shape.subset,
    show 3 / (2 * (2:ℝ≥0∞).toReal) = 3/4 by norm_num] at h₀
  rw [P.image,P.shape.restrict Subset.rfl P.shape.subset,
    funext (LapseEnergy.energy_length hg f)] at h₁
  refine (h₀.trans (mul_le_mul_right (he.trans (mul_le_mul_right h₁ _)) _)).trans_eq ?_
  have hΛ := P.positive
  have hs := P.shape.pos
  have hc : P.Λ^(3/4:ℝ) * (√3 * P.shape.side * P.Λ^(5/4:ℝ)) = P.cost := by
    rw [mul_left_comm,← Real.rpow_add hΛ,show (3:ℝ)/4+5/4=2 by norm_num,Real.rpow_two]
    rfl
  rw [← hc,ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le (3/4:ℝ)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ √3 * P.shape.side),mul_assoc,mul_assoc]

end Patch
end Curvature.Green.Capacity
