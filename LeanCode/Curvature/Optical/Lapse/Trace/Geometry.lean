import Curvature.Optical.Lapse.Trace.Area
import Curvature.Measure.ChartDensity

/-!
# Global transverse coordinates and induced area on a manifold

For `st:first-optical:connection-lapse:trace`, the product
diffeomorphism has domain ℝ × ℝ² in the standard Euclidean
splitting of ℝ³. Use the actual induced metric on each plane
and its Riemannian volume pushed forward to the ambient leaf.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Lapse
open Harmonic (X volumeMeasure)
open Bel.Phase (Plane split)
open Sobolev (axis)
open SpatialCap (Comparable)
local notation "S" => 𝓘(ℝ,X)
local notation "P" => 𝓘(ℝ,Plane)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ

namespace ChartData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {g : BilinearField S M} (hg : IsRiemannian S g) (e : X ≃ₘ^∞⟮S,S⟯ M) {K : ℝ}

def chart : MetricCoordinates S M := MetricCoordinates.ofOpen e.toHomeomorph.toOpenPartialHomeomorph
  (e.contMDiff.of_le (by simp)).contMDiffOn (e.symm.contMDiff.of_le (by simp)).contMDiffOn

def Φ (z : ℝ × Plane) := e (split z)
def plane (s : ℝ) (u : Plane) := Φ e (s,u)

def velocity (s : ℝ) (u : Plane) : TangentSpace S (plane e s u) :=
  mfderiv S S e (split (s,u)) (split (1,0))

omit [IsManifold S ∞ M] in
theorem plane_smooth (s : ℝ) : ContMDiff P S ∞ (plane e s) :=
  e.contMDiff.comp (split.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff

omit [IsManifold S ∞ M] in
theorem plane_tangent (s : ℝ) (u v : Plane) :
    mfderiv P S (plane e s) u v =
      mfderiv S S e (split (s,u)) (split (0,v)) := by
  let f := fun w : Plane => split (s,w)
  have hf : HasFDerivAt f (split.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Plane)) u :=
    split.hasFDerivAt.comp u (hasFDerivAt_prodMk_right s u)
  have H := mfderiv_comp u (e.mdifferentiable (by simp) _) hf.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hf.fderiv] at H
  exact DFunLike.congr_fun H v

include hg in
theorem plane_spatial (s : ℝ) : IsRiemannian P (inducedField P S (plane e s) g) := by
  have hi (x : Plane) : Function.Injective (mfderiv P S (plane e s) x) := by
    intro v w h
    rw [plane_tangent,plane_tangent] at h
    exact congrArg Prod.snd (split.injective
      ((e.mfderivToContinuousLinearEquiv (by simp) _).injective h))
  have hs := plane_smooth e s
  refine ⟨smooth_inducedField hg.toSmoothMetric (hs.mdifferentiable (by simp))
    (chartExtensions_of_smooth hs) (inducedField_nondegenerate_of_positive hg.positive hi),
    fun x v hv => hg.positive _ _ ((map_ne_zero_iff _ (hi x)).mpr hv)⟩

omit [IsManifold S ∞ M] in
theorem chart_form (g : BilinearField S M) (x v w : X) :
    (chart e).form g x v w = inducedField S S e g x v w := by
  rw [MetricCoordinates.form_apply,MetricCoordinates.paramD,
    mfderivWithin_of_mem_nhds (show (chart e).source ∈ 𝓝 x from univ_mem)]
  rfl

omit [IsManifold S ∞ M] in
theorem plane_form (g : BilinearField S M) (s : ℝ) (u v w : Plane) :
    inducedField P S (plane e s) g u v w =
      inducedField S S e g (split (s,u)) (split (0,v)) (split (0,w)) := by
  rw [inducedField_apply,plane_tangent,plane_tangent]
  rfl

omit [IsManifold S ∞ M] in
theorem velocity_bound (hc : ∀ x, Comparable K (inducedField S S e g x))
    (s : ℝ) (u : Plane) :
    g (plane e s u) (velocity e s u) (velocity e s u) ≤ K := by
  have H := (hc (split (s,u)) (split (1,0))).2
  exact H.trans_eq (by rw [Bel.Phase.split,Bel.LevelCoordinate.insert_axis,
    Sobolev.norm_axis,one_pow,mul_one])

def induced (s : ℝ) : Measure Plane := (plane_spatial hg e s).volumeMeasure b₂

theorem induced_le (hK : 1 ≤ K) (hc : ∀ x, Comparable K (inducedField S S e g x))
    (s : ℝ) : induced hg e s ≤ ENNReal.ofReal K • volume := by
  have hid : ContMDiff P P 1 (id : Plane → Plane) := contMDiff_id
  let C : MetricCoordinates P Plane := MetricCoordinates.ofOpen (OpenPartialHomeomorph.refl Plane)
    hid.contMDiffOn hid.contMDiffOn
  let G := inducedField P S (plane e s) g
  have ht (x : Plane) : C.form G x = G x := by
    ext v w
    rw [MetricCoordinates.form_apply,MetricCoordinates.paramD,
      mfderivWithin_of_mem_nhds (show C.source ∈ 𝓝 x from univ_mem)]
    change G x (mfderiv P P id x v) (mfderiv P P id x w) = _
    rw [mfderiv_id]
    rfl
  have hh (x : Plane) : C.density b₂ G x ≤ K := by
    rw [(plane_spatial hg e s).chart_density b₂ C (show x ∈ C.source from mem_univ _),ht]
    have he := areaDensity_le hK (hc (split (s,x))) (fun _ _ => hg.symm _ _ _)
    have hm : Chart.gram (G x) (b₂).toBasis =
        Matrix.of (fun i j : Fin 2 => inducedField S S e g (split (s,x))
          (split (0,axis i)) (split (0,axis j))) := by
      ext i j
      rw [Chart.gram_apply,Matrix.of_apply]
      simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
      exact plane_form e g s x (axis i) (axis j)
    rw [hm]
    exact he
  refine Measure.le_iff.mpr fun U hU => ?_
  rw [induced,SmoothMetric.volumeMeasure_chart _ _ C hU (subset_univ _),
    Measure.smul_apply,smul_eq_mul,← setLIntegral_const]
  change (∫⁻ y in id '' U, _) ≤ _
  rw [image_id]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hh x)

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

def area (s : ℝ) := (induced hg e s).map (plane e s)

omit [SecondCountableTopology M] in
theorem area_le (hK : 1 ≤ K) (hc : ∀ x, Comparable K (inducedField S S e g x))
    (s : ℝ) : area hg e s ≤ ENNReal.ofReal K • volume.map (plane e s) := by
  have hm := (plane_smooth e s).continuous.measurable
  refine Measure.le_iff.mpr fun U hU => ?_
  rw [area,Measure.map_apply hm hU,Measure.smul_apply,Measure.map_apply hm hU]
  exact induced_le hg e hK hc s _

theorem volume_le (hK : 1 ≤ K) (hc : ∀ x, Comparable K (inducedField S S e g x)) :
    ((volume : Measure ℝ).prod volume).map (Φ e) ≤
      ENNReal.ofReal (K^(3/2:ℝ)) • volumeMeasure hg := by
  have hm := e.continuous.measurable
  have h (x : X) : 1 ≤ K^(3/2:ℝ) * (chart e).density b₀ g x := by
    have hu := volume_weight (G := inducedField S S e g x) hK (fun _ _ => hg.symm _ _ _) (hc x)
    rw [density_eq (G := inducedField S S e g x) hK (fun _ _ => hg.symm _ _ _) (hc x)] at hu
    have he : (chart e).form g x = inducedField S S e g x :=
      ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => chart_form e g x v w
    rw [MetricCoordinates.density,he]
    exact hu
  change ((volume : Measure ℝ).prod volume).map (e ∘ split) ≤ _
  rw [← Measure.map_map hm split.continuous.measurable,Bel.Phase.measurePreserving_split.map_eq]
  refine Measure.le_iff.mpr fun U hU => ?_
  have he : (chart e).invFun '' U = e ⁻¹' U := by
    change e.symm '' U = e ⁻¹' U
    exact e.toEquiv.symm.image_eq_preimage_symm U
  rw [Measure.map_apply hm hU,Measure.smul_apply,volumeMeasure,
    hg.volumeMeasure_chart _ (chart e) hU (subset_univ _),he,
    smul_eq_mul,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_one _).symm.trans_le (lintegral_mono fun x => ?_)
  simpa only [ENNReal.ofReal_one,ENNReal.ofReal_mul (Real.rpow_nonneg
    (zero_le_one.trans hK) (3/2:ℝ))] using ENNReal.ofReal_le_ofReal (h x)

end ChartData
end Curvature.Optical.Lapse
