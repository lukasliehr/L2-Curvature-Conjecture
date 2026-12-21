import Curvature.Bel.Phase.PatchIntegral
import Curvature.ScalarRegion.MetricNorm.Basic

/-!
# Comparison of volume and induced section area

For `st:first-optical:connection-lapse:trace`, the transverse
coordinate is split off by a volume-preserving linear equivalence.
The section Gram determinant uses the two remaining columns.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Lapse
open Harmonic (X)
open Bel.Phase (Plane split)
open Sobolev (axis)
open SpatialCap (Comparable matrix)
open ScalarRegion.MetricNorm (measure density)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem norm_spatial (v : Plane) : ‖split (0,v)‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp [split,Bel.LevelCoordinate.insert]

def areaDensity (G : Chart.Form X) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Fin 2 => G (split (0,axis i)) (split (0,axis j))).det

theorem areaDensity_le {K : ℝ} (hK : 1 ≤ K) {G : Chart.Form X} (hc : Comparable K G)
    (hs : ∀ u v, G u v = G v u) : areaDensity G ≤ K := by
  have hp := zero_lt_one.trans_le hK
  let v (i : Fin 2) := split (0,axis i)
  have he (i : Fin 2) : 0 ≤ G (v i) (v i) ∧ G (v i) (v i) ≤ K := by
    obtain ⟨hl,hu⟩ := hc (v i)
    refine ⟨(by positivity : 0 ≤ K⁻¹ * ‖v i‖^2).trans hl,hu.trans_eq ?_⟩
    rw [show v i = _ from rfl,norm_spatial,Sobolev.norm_axis,one_pow,mul_one]
  rw [areaDensity,Matrix.det_fin_two,Real.sqrt_le_iff]
  refine ⟨hp.le,?_⟩
  change G (v 0) (v 0) * G (v 1) (v 1) - G (v 0) (v 1) * G (v 1) (v 0) ≤ K^2
  rw [hs (v 1) (v 0),← sq,sq K]
  exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul (he _).2 (he _).2 (he _).1 hp.le)

theorem volume_weight {K : ℝ} (hK : 1 ≤ K) {G : Chart.Form X}
    (hs : ∀ u v, G u v = G v u) (hc : Comparable K G) :
    1 ≤ K^(3/2:ℝ) * density G := by
  have hp := zero_lt_one.trans_le hK
  have h := (SpatialCap.density_bound hK hs hc).1.1
  rw [neg_div,Real.rpow_neg hp.le] at h
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hp _)).mp h

theorem density_eq {K : ℝ} (hK : 1 ≤ K) {G : Chart.Form X}
    (hs : ∀ u v, G u v = G v u) (hc : Comparable K G) :
    density G = metricDensity b₀ G := by
  have hp : ∀ v, v ≠ 0 → 0 < G v v := fun v hv =>
    (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hK)) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hc v).1
  rw [metricDensity_of_positive _ hs hp,density]
  have he : Chart.gram G (b₀).toBasis = SpatialCap.matrix G := by
    ext i j
    rw [Chart.gram_apply,SpatialCap.matrix,Matrix.of_apply]
    simp [axis]
  rw [he]

variable (y : X ≃ₘ^∞⟮S,S⟯ X) (G : X → Chart.Form X)

def parameter (v : ℝ) (u : Plane) := y.symm (split (v,u))

def sectionGram (v : ℝ) (u : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => G (parameter y v u)
    (fderiv ℝ (parameter y v) u (axis i)) (fderiv ℝ (parameter y v) u (axis j))

def area (v : ℝ) : Measure X :=
  (volume.withDensity fun u => ENNReal.ofReal (Real.sqrt (sectionGram y G v u).det)).map
    (parameter y v)

theorem parameter_derivative (v : ℝ) (u w : Plane) :
    fderiv ℝ (parameter y v) u w =
      fderiv ℝ y.symm (split (v,u)) (split (0,w)) := by
  have hy := (contMDiff_iff_contDiff.mp y.symm.contMDiff).differentiable (by simp)
  have hh := (hy (split (v,u))).hasFDerivAt.comp u
    (split.hasFDerivAt.comp u (hasFDerivAt_prodMk_right v u))
  exact DFunLike.congr_fun hh.fderiv w

variable {K : ℝ}

theorem area_le (hK : 1 ≤ K) (hs : ∀ x u v, G x u v = G x v u)
    (hc : ∀ z, Comparable K (pullForm (fderiv ℝ y.symm z) (G (y.symm z)))) (v : ℝ) :
    area y G v ≤ ENNReal.ofReal K • volume.map (parameter y v) := by
  have hΦ : Measurable (parameter y v) :=
    y.symm.continuous.measurable.comp (split.continuous.measurable.comp
      (measurable_const.prodMk measurable_id))
  have h (u : Plane) : Real.sqrt (sectionGram y G v u).det ≤ K := by
    have H := areaDensity_le hK (hc (split (v,u))) (fun _ _ => hs _ _ _)
    unfold sectionGram
    simp_rw [parameter_derivative]
    exact H
  refine Measure.le_iff.mpr fun U hU => ?_
  rw [area,Measure.map_apply hΦ hU,Measure.smul_apply,Measure.map_apply hΦ hU,
    withDensity_apply _ (hΦ hU),smul_eq_mul,← setLIntegral_const]
  exact lintegral_mono fun u => ENNReal.ofReal_le_ofReal (h u)

theorem volume_le (hK : 1 ≤ K) (hs : ∀ x u v, G x u v = G x v u)
    (hg : ∀ z, Comparable K (G z))
    (hc : ∀ z, Comparable K (pullForm (fderiv ℝ y.symm z) (G (y.symm z)))) :
    ((volume : Measure ℝ).prod volume).map (y.symm ∘ split) ≤
      ENNReal.ofReal (K^(3/2:ℝ)) • measure G := by
  have hm := y.symm.continuous.measurable
  have hd := (contMDiff_iff_contDiff.mp y.symm.contMDiff).differentiable (by simp)
  rw [← Measure.map_map hm split.continuous.measurable,Bel.Phase.measurePreserving_split.map_eq]
  refine Measure.le_iff.mpr fun U hU => ?_
  let D := y.symm ⁻¹' U
  have he : y.symm '' D = U := image_preimage_eq _ y.symm.surjective
  have hi := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hm hU)
    (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt) y.symm.injective.injOn
    (fun x => ENNReal.ofReal (density (G x)))
  rw [he] at hi
  rw [Measure.map_apply hm hU,Measure.smul_apply,ScalarRegion.MetricNorm.measure,withDensity_apply _ hU,hi,
    smul_eq_mul,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_one D).symm.trans_le (lintegral_mono fun x => ?_)
  have h := volume_weight hK (G := pullForm (fderiv ℝ y.symm x) (G (y.symm x)))
    (fun _ _ => hs _ _ _) (hc x)
  rw [density_eq (G := pullForm (fderiv ℝ y.symm x) (G (y.symm x))) hK (fun _ _ => hs _ _ _) (hc x),
    metricDensity_transition b₀ (B := pullForm (fderiv ℝ y.symm x) (G (y.symm x))) (C := G (y.symm x)) (fderiv ℝ y.symm x) (fun _ _ => rfl),
    ← density_eq hK (hs _) (hg _),mul_comm (density _)] at h
  simpa only [ENNReal.ofReal_one,ENNReal.ofReal_mul (Real.rpow_nonneg
    (zero_le_one.trans hK) (3/2:ℝ)), ENNReal.ofReal_mul (abs_nonneg _)]
    using ENNReal.ofReal_le_ofReal h

end Curvature.Optical.Lapse
