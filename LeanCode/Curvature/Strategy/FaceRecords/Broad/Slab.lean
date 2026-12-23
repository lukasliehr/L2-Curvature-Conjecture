import Curvature.Strategy.FaceRecords.Basic
import Curvature.Strategy.Provisional.AngularCharts
import Curvature.Optical.FixedFace.Broad.Inputs

/-!
# The slab inputs of the broad estimates from the face records

First part of `st:fd152-2:angular`. The lapse data of the prefix at any size `ℓ ≥ 16m`, the plus
seed, the two signed phases and the two tests on the plus branch are the items (i), (ii) and (iii)
of `st:fm114-1:broad-inputs` with `K_ch = 2`. The charts of these inputs in a round basis are the
transported angular charts.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.FixedFace (Numbers SlabInputs)
open Optical.NormalData (Event Sign plus minus)
open Optical.NormalizedPhase (AngularBasis label scaled)
open Parabolic (spatialDeriv)

section Linear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : E → F}

/-- The first and second derivative of the image under a linear map. -/
theorem fderiv_linear (hf : ContDiff ℝ ∞ f) (x : E) :
    ‖fderiv ℝ (fun x => L (f x)) x‖ ≤ ‖L‖ * ‖fderiv ℝ f x‖ ∧
      ‖fderiv ℝ (fderiv ℝ fun x => L (f x)) x‖ ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have h₁ (x : E) : fderiv ℝ (fun x => L (f x)) x = L.comp (fderiv ℝ f x) :=
    (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  refine ⟨(h₁ x).symm ▸ L.opNorm_comp_le _,?_⟩
  have h₂ : fderiv ℝ (fun x => L (f x)) = fun x => L.comp (fderiv ℝ f x) := funext h₁
  have h₃ := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h₄ : HasFDerivAt (fun x => L.comp (fderiv ℝ f x))
      ((ContinuousLinearMap.compL ℝ E F G L).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.compL ℝ E F G L).hasFDerivAt.comp x h₃
  rw [h₂,h₄.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (L.opNorm_comp_le _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

end Linear

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} (I : Inputs P D hs S d z) {Λ : ℝ} (hc : Compared I.toFramed Λ) {a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ a)

/-- The normal product of the lapse data is the one of the uniform datum. -/
theorem Inputs.product_eq : FixedFace.product (I.lapseData hc ha hm) =
    (I.uniformDatum hc).product := rfl

/-- The derivative bounds of the coefficients with the operator norm of the metric matrices. -/
theorem Inputs.metric_regularity : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ x,
    max ‖spatialDeriv (FixedFace.product (I.lapseData hc ha hm)).n (t,x)‖
      ‖spatialDeriv (FixedFace.product (I.lapseData hc ha hm)).g (t,x)‖ ≤ B ∧
    max ‖spatialDeriv (spatialDeriv (FixedFace.product (I.lapseData hc ha hm)).n) (t,x)‖
      ‖spatialDeriv (spatialDeriv (FixedFace.product (I.lapseData hc ha hm)).g) (t,x)‖ ≤ B := by
  obtain ⟨C,hC⟩ := I.derivatives
  let L := LinearMap.toContinuousLinearMap (FixedFace.coefMatrix)
  refine ⟨max 1 ‖L‖ * max 0 C,by positivity,fun t ht x => ?_⟩
  have hg : ContDiff ℝ ∞ fun x => I.g (t,x) := (FixedFace.smooth_of I.smooth_g).spatial ht
  have h₀ : C ≤ max 1 ‖L‖ * max 0 C := (le_max_right 0 C).trans
    (le_mul_of_one_le_left (le_max_left _ _) (le_max_left _ _))
  have h₁ {y : ℝ} (hy : y ≤ C) : ‖L‖ * y ≤ max 1 ‖L‖ * max 0 C :=
    (mul_le_mul_of_nonneg_left (hy.trans (le_max_right 0 C)) (norm_nonneg L)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 ‖L‖) (le_max_left 0 C))
  obtain ⟨h₂,h₃⟩ := hC t ht x
  obtain ⟨h₄,h₅⟩ := fderiv_linear L hg x
  exact ⟨max_le (((le_max_left _ _).trans h₂).trans h₀)
      (h₄.trans (h₁ ((le_max_right _ _).trans h₂))),
    max_le (((le_max_left _ _).trans h₃).trans h₀) (h₅.trans (h₁ ((le_max_right _ _).trans h₃)))⟩

/-- The bounds of the angular data as chart bounds of the normalized phases on the product. -/
theorem AngularRecord.signed_bounds {K₀ : ℝ} {I : Inputs P D hs S d z} (R : AngularRecord I K₀)
    (hc : Compared I.toFramed Λ) (σ : Sign) {q : Event}
    (hq : q ∈ (I.uniformDatum hc).product.slab) (θ : Sphere) :
    (I.uniformDatum hc).product.b (scaled σ (I.transported.u σ)) q θ ∈ Icc (2:ℝ)⁻¹ 2 ∧
      ‖angularD ((I.uniformDatum hc).product.b (scaled σ (I.transported.u σ)) q) θ‖ ≤ 2 ∧
        ∀ v, (2:ℝ)⁻¹ * ‖v‖^2 ≤
            (I.uniformDatum hc).product.G (scaled σ (I.transported.u σ)) q θ v v ∧
          (I.uniformDatum hc).product.G (scaled σ (I.transported.u σ)) q θ v v ≤ 2 * ‖v‖^2 := by
  have H := R.comparison σ
  have hb : (I.uniformDatum hc).product.b (scaled σ (I.transported.u σ)) q =
      I.transported.b σ q := funext fun ν => (I.uniformDatum hc).product_b hq.1 ν
  have hV : (I.uniformDatum hc).product.V (scaled σ (I.transported.u σ)) q =
      I.transported.V σ q := funext fun ν => (I.uniformDatum hc).product_V hq.1 ν
  have hG : (I.uniformDatum hc).product.G (scaled σ (I.transported.u σ)) q θ =
      angularGram I.transported σ q θ := by
    rw [NormalizedPhase.Product.G,NormalizedPhase.Product.W,hV,(I.uniformDatum hc).product_slice]
    rfl
  rw [hb,hG]
  exact ⟨H.null_lapse q hq.1 θ,H.angular q hq.1 θ,H.gram q hq.1 θ⟩

namespace FaceRecords
variable {k : RecordConstants} {I : Inputs P D hs S d z} (F : FaceRecords k I)

include F in
/-- The two tests of the ray theorem on the plus branch at every size `h` above both constants. -/
theorem tests (hc : Compared I.toFramed Λ) {h : ℝ} (hb : k.broad * z.η ≤ h)
    (hC : k.cap * z.η ≤ h) :
    NormalizedPhase.RayTest (I.uniformDatum hc).product (scaled plus (I.transported.u plus))
        (Icc 0 S) h ∧
      NormalizedPhase.InitialTest (I.uniformDatum hc).product
        (scaled plus (I.transported.u plus)) h :=
  ⟨(I.uniformDatum hc).ray_test fun θ v _ hγ => (raySum_le hγ S).trans ((F.rays plus θ v).trans
      (ENNReal.ofReal_le_ofReal hb)),
    (I.uniformDatum hc).initial_test (fun θ x => F.plus_cap x θ)
      ((mul_le_mul_of_nonneg_left I.input (zero_le_one.trans k.one_cap)).trans hC)⟩

/-- Items (i), (ii) and (iii) of the broad inputs with `K_ch = 2` at the sizes `h` and `ℓ = a`. -/
def slabInputs (hc : Compared I.toFramed Λ) {K h : ℝ} (hK : 9 * 2^6 ≤ K)
    (ht : a ≤ Lapse.provisionalThreshold Λ) (hh : h ≤ 1/1000) (hb : k.broad * z.η ≤ h)
    (hC : k.cap * z.η ≤ h) : SlabInputs K Λ S h a where
  slab := I.lapseData hc ha hm
  lapseSmall := ht
  small := ⟨(mul_nonneg (zero_le_one.trans k.one_broad) z.η_mem.1.le).trans hb,hh⟩
  numbers := {
    B₁ := (I.metric_regularity hc ha hm).choose
    B₂ := (I.metric_regularity hc ha hm).choose
    K₀ := max 0 F.angular.hessian.choose
    c₀ := 3/4
    C₀ := 5/4
    A₀ := k.seed
    first_nonneg := (I.metric_regularity hc ha hm).choose_spec.1
    second_nonneg := (I.metric_regularity hc ha hm).choose_spec.1
    hessian_nonneg := le_max_left _ _
    initial_pos := by norm_num
    initial_ordered := by norm_num
    one_le := k.one_seed }
  metricRegularity := (I.metric_regularity hc ha hm).choose_spec.2
  seed := I.plusSeed
  seed_smooth := NormalData.slice_smooth (I.transported.smooth plus) (zero_time I.transported)
  seedBounds := ⟨F.angular.gradient,fun θ x => (F.angular.hessian.choose_spec θ x).trans
    (le_max_right _ _),F.angular.seed⟩
  u := I.transported.u
  signedPhases := (I.uniformDatum hc).signed_phase I.capValues.reflection
  branch := plus
  chartRaySize := (F.tests hc hb hC).1
  chartCapSize := (F.tests hc hb hC).2
  Kch := 2
  chart_one := one_le_two
  chart_le := hK
  signedChartBounds σ _ hq θ := F.angular.signed_bounds hc σ hq θ

end FaceRecords

end Curvature.Strategy.Provisional
