import Curvature.Optical.ClosedData.Basic

/-!
# Ambient chart metric and Christoffel symbols through the time caps

For `st:x3-098:closed-optical-data` and `st:ff098-1:ambient`, work
in the ambient product coordinates. The final differential in the
Christoffel formula is within the whole closed cylinder. Both tangent
arguments can be arbitrary ambient vectors, including on either cap.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open Chart (Form Lin)
open NormalFoliation (time space)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def productForm (n : ℝ) (h : Form E) : Form (ℝ × E) :=
  let L := ContinuousLinearMap.fst ℝ ℝ E
  let R := ContinuousLinearMap.snd ℝ ℝ E
  (-(n^2)) • (L.smulRight L) + (R.precomp ℝ).comp (h.comp R)

theorem productForm_apply (n : ℝ) (h : Form E) (u v : ℝ × E) :
    productForm n h u v = -n^2 * u.1 * v.1 + h u.2 v.2 := by
  rw [mul_assoc]
  rfl

theorem productForm_smooth {n : ℝ × E → ℝ} {h : ℝ × E → Form E} {W : Set (ℝ × E)}
    (hn : ContDiffOn ℝ ∞ n W) (hh : ContDiffOn ℝ ∞ h W) :
    ContDiffOn ℝ ∞ (fun z => productForm (n z) (h z)) W :=
  ((hn.pow 2).neg.smul contDiffOn_const).add
    (contDiffOn_const.clm_comp (hh.clm_comp contDiffOn_const))

variable [FiniteDimensional ℝ E]

theorem productForm_invertible {n : ℝ} {h : Form E}
    (hn : 0 < n) (hh : ∀ v, v ≠ 0 → 0 < h v v) : (productForm n h).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v huv
  have he : productForm n h (u-v) = 0 := by rw [map_sub,huv,sub_self]
  have ht := DFunLike.congr_fun he (time E)
  rw [productForm_apply,_root_.zero_apply] at ht
  simp only [time,mul_one,map_zero,add_zero] at ht
  have h₀ : (u-v).1 = 0 :=
    (mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hn.ne'))
  have h₁ : (u-v).2 = 0 := by
    by_contra hv
    have hz := DFunLike.congr_fun he (space (u-v).2)
    rw [productForm_apply,_root_.zero_apply] at hz
    simp only [space,mul_zero,zero_add] at hz
    exact (hh _ hv).ne' hz
  exact sub_eq_zero.mp (Prod.ext h₀ h₁)

variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M)
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M} {z : ℝ × E}

local notation "S" => 𝓘(ℝ,E)

def metricIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : Form (ℝ × E) :=
  productForm (d.ambient.lapseIn χ z) (d.ambient.spatialIn χ z)

theorem metricIn_apply (χ : OpenPartialHomeomorph M E) (z u v : ℝ × E) :
    d.metricIn χ z u v =
      -(d.ambient.lapseIn χ z)^2 * u.1 * v.1 + d.ambient.spatialIn χ z u.2 v.2 :=
  productForm_apply _ _ _ _

theorem metricIn_ext (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ cylinder a c M) (hx : p.2 ∈ χ.source) :
    Coarea.ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.metricIn χ) := by
  obtain ⟨n,U,ho,hu,hn,en⟩ := d.lapse_ext χ hχ p hp hx
  obtain ⟨h,V,hv,hw,hh,eh⟩ := d.spatial_ext χ hχ p hp hx
  refine ⟨_,U ∩ V,ho.inter hv,⟨hu,hw⟩,productForm_smooth (hn.mono inter_subset_left)
    (hh.mono inter_subset_right),?_⟩
  intro y hy
  exact congrArg₂ productForm (en ⟨hy.1,hy.2.1⟩) (eh ⟨hy.1,hy.2.2⟩)

theorem spatialIn_positive (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ cylinder a c M) (hx : p.2 ∈ χ.source) (v : E) (hv : v ≠ 0) :
    0 < d.ambient.spatialIn χ (coords χ p) v v := by
  rw [NormalFoliation.Data.spatialIn,coords,Atlas.coefficients_apply hχ hx]
  exact (d.riemannian p.1 hp.1).positive p.2 _
    ((map_ne_zero_iff _ (Atlas.differential hχ hx).symm.injective).mpr hv)

theorem metricIn_symm (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ cylinder a c M) (hx : p.2 ∈ χ.source) (u v : ℝ × E) :
    d.metricIn χ (coords χ p) u v = d.metricIn χ (coords χ p) v u := by
  have h := (d.riemannian p.1 hp.1).toSmoothMetric.chart_metric hχ
  rw [metricIn_apply,metricIn_apply,mul_right_comm]
  exact congrArg (_ + ·) (h.symm _ (χ.map_source hx) _ _)

theorem metricIn_invertible (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ cylinder a c M) (hx : p.2 ∈ χ.source) :
    (d.metricIn χ (coords χ p)).IsInvertible :=
  productForm_invertible (d.positive _ hp.1 _) (d.spatialIn_positive hχ hp hx)

def Γ (χ : OpenPartialHomeomorph M E) (z : ℝ × E) :
    Lin (ℝ × E) (Lin (ℝ × E) (ℝ × E)) :=
  (ContinuousLinearMap.compL ℝ (ℝ × E) (Lin (ℝ × E) ℝ) (ℝ × E)
    (d.metricIn χ z).inverse).comp
      (Chart.koszul (fderivWithin ℝ (d.metricIn χ) (cylinder a c E) z))

theorem Γ_apply (χ : OpenPartialHomeomorph M E) (z u v : ℝ × E) :
    d.Γ χ z u v = (d.metricIn χ z).inverse
      (Chart.koszul (fderivWithin ℝ (d.metricIn χ) (cylinder a c E) z) u v) := rfl

theorem Γ_eq {W : Set (ℝ × E)} {g : ℝ × E → Form (ℝ × E)}
    (ho : IsOpen W) (hz : z ∈ cylinder a c E ∩ W)
    (hg : ContDiffOn ℝ ∞ g W) (he : EqOn g (d.metricIn χ) (cylinder a c E ∩ W)) :
    d.Γ χ z = Chart.christoffel g z := by
  have hv : g =ᶠ[𝓝[cylinder a c E] z] d.metricIn χ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz.2)]
      with y h₁ h₂ using he ⟨h₁,h₂⟩
  rw [Γ,← hv.fderivWithin_eq (he hz),fderivWithin_eq_fderiv (unique d.lt z hz.1)
    ((hg.contDiffAt (ho.mem_nhds hz.2)).differentiableAt (by simp)),← he hz]
  rfl

end Curvature.Optical.ClosedData
