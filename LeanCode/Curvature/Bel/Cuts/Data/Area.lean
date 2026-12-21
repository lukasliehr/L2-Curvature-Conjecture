import Curvature.Bel.Cuts.Data.Manifold
import Curvature.Measure.Coarea.FoliationChart.Volume
import Curvature.Measure.ChartDensity.Embedding

/-!
# Euclidean volume of a regular zero level

For `st:fd021-1:cut-data`, first place the hypersurface inside its
Euclidean ambient model. The induced Riemannian volume and the
gradient both use this same identification. In particular a pair
of real time and spatial coordinates has the square-sum metric,
even though the product topology uses the maximum norm.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Bel.Cuts.Level

open Sobolev (Domain axis)
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Level n V)
local notation "S" => 𝓘(ℝ,Domain n)
local notation "A" => 𝓘(ℝ,Domain (n+1))

def embed (p : L.Z) : Domain (n+1) := L.euclidean p.val

theorem smooth_embed : ContMDiff S A ∞ L.embed :=
  L.euclidean.contDiff.contMDiff.comp L.smooth_val

theorem embedding : Topology.IsEmbedding L.embed :=
  L.euclidean.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal

theorem injective (p : L.Z) : Function.Injective (mfderiv S A L.embed p) := by
  have he := mfderiv_comp p L.euclidean.differentiableAt.mdifferentiableAt
    (L.smooth_val.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv,L.euclidean.hasFDerivAt.fderiv] at he
  intro u v huv
  apply L.immersion p
  apply L.euclidean.injective
  exact (DFunLike.congr_fun he.symm u).trans (huv.trans (DFunLike.congr_fun he v))

def metric : BilinearField S L.Z :=
  inducedField S A L.embed (euclideanField (Domain (n+1)))

theorem positive (p : L.Z) (u : TangentSpace S p) (hu : u ≠ 0) : 0 < L.metric p u u := by
  let v : Domain (n+1) := mfderiv S A L.embed p u
  have hv : v ≠ 0 := (map_ne_zero_iff _ (L.injective p)).mpr hu
  change 0 < ⟪v,v⟫
  exact real_inner_self_pos.mpr hv

theorem riemannian : IsRiemannian S L.metric := by
  refine ⟨smooth_inducedField euclideanField_smooth
    (L.smooth_embed.mdifferentiable (by simp)) (chartExtensions_of_smooth L.smooth_embed) ?_,
    L.positive⟩
  intro p v w he
  by_contra hn
  have hh := L.positive p (v-w) (sub_ne_zero.mpr hn)
  change L.metric p v = L.metric p w at he
  rw [map_sub (L.metric p),he,sub_self,zero_apply] at hh
  exact hh.false

def differential (x : V) : Domain (n+1) →L[ℝ] ℝ :=
  (fderiv ℝ L.f x).comp L.euclidean.symm.toContinuousLinearMap

def gradient (x : V) : Domain (n+1) :=
  (InnerProductSpace.toDual ℝ _).symm (L.differential x)

theorem gradient_apply (x : V) (v : V) :
    ⟪L.gradient x,L.euclidean v⟫ = fderiv ℝ L.f x v := by
  rw [gradient,InnerProductSpace.toDual_symm_apply,differential,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]

theorem gradient_ne {x : V} (hx : x ∈ L.Z) : L.gradient x ≠ 0 := by
  intro he
  apply L.regular x hx.1 hx.2
  ext1 v
  rw [← L.gradient_apply,he,inner_zero_left]
  rfl

theorem gradient_continuous : ContinuousOn L.gradient L.W :=
  (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
    ((L.smooth.continuousOn_fderiv_of_isOpen L.openW (by simp)).clm_comp continuousOn_const)

def factor (p : L.Z) := ‖L.gradient p.val‖⁻¹

theorem factor_pos (p : L.Z) : 0 < L.factor p :=
  inv_pos.mpr (norm_pos_iff.mpr (L.gradient_ne p.property))

theorem factor_continuous : Continuous L.factor :=
  ((L.gradient_continuous.mono L.zeros).restrict.norm).inv₀ fun p =>
    (norm_pos_iff.mpr (L.gradient_ne p.property)).ne'

abbrev basis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

def area : Measure L.Z := L.riemannian.volumeMeasure (basis n)

def weighted : Measure L.Z := L.area.withDensity fun p => ENNReal.ofReal (L.factor p)

def surface : Measure V := L.area.map Subtype.val

def σ : Measure V := L.weighted.map Subtype.val

theorem area_finite : IsLocallyFiniteMeasure L.area :=
  (L.riemannian.toSmoothMetric.volumeMeasure_properties (basis n)).1

theorem weighted_finite : IsLocallyFiniteMeasure L.weighted := by
  letI := L.area_finite
  exact IsLocallyFiniteMeasure.withDensity_ofReal L.factor_continuous

theorem surface_finite {K : Set V} (hk : IsCompact K) (hs : K ⊆ L.Z) :
    L.surface K < ⊤ := by
  letI := L.area_finite
  have h : IsCompact ((Subtype.val : L.Z → V) ⁻¹' K) :=
    Subtype.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset
      (by rw [Subtype.range_coe]; exact hs)]; exact hk)
  rw [surface,Measure.map_apply measurable_subtype_coe hk.measurableSet]
  exact h.measure_lt_top

theorem sigma_finite {K : Set V} (hk : IsCompact K) (hs : K ⊆ L.Z) :
    L.σ K < ⊤ := by
  letI := L.weighted_finite
  have h : IsCompact ((Subtype.val : L.Z → V) ⁻¹' K) :=
    Subtype.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset
      (by rw [Subtype.range_coe]; exact hs)]; exact hk)
  rw [σ,Measure.map_apply measurable_subtype_coe hk.measurableSet]
  exact h.measure_lt_top

end Curvature.Bel.Cuts.Level
