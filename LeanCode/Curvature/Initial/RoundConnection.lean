import Curvature.Initial.Coercivity.Setting.Round
import Curvature.Measure.Coarea.Polar.Metric
import Curvature.Geometry.OpenConnection

/-!
# Round Levi-Civita connection in ambient coordinates

Lemma 45.8 (`st:fm057-2:round-connection`). In an arbitrary smooth
parametrization, differentiate the two slots of the induced metric.
Symmetry of the second differential identifies the lower Christoffel
symbol with the tangential pairing of the second derivative of the
inclusion. The connection formula follows on the given open set.
-/

open Filter Metric Set Manifold IsManifold Bundle VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.RoundConnection

open Angular (Sphere Space ChartPlane planeAt identifyPlane tangentIncl)
open Coarea.Polar (roundMetric round_riemannian round_coefficients)
open Atlas (coefficients differential vectorCoords)

local notation "I" => (𝓡 2)
local notation "J" => 𝓘(ℝ,Space)
local notation "R" => round_riemannian.toSmoothMetric

variable {χ : OpenPartialHomeomorph Sphere ChartPlane} {p : Sphere} {x : ChartPlane}

def position (χ : OpenPartialHomeomorph Sphere ChartPlane) (x : ChartPlane) : Space :=
  (χ.symm x).val

theorem smooth_position (hχ : χ ∈ maximalAtlas I ∞ Sphere) :
    ContDiffOn ℝ ∞ (position χ) χ.target :=
  contMDiffOn_iff_contDiffOn.mp ((contMDiff_coe_sphere (n := 2)).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas hχ))

theorem chart_deriv {V : Sphere → Space} {B : ChartPlane → Space}
    (hχ : χ ∈ maximalAtlas I ∞ Sphere) (hp : p ∈ χ.source) (hv : V =ᶠ[𝓝 p] B ∘ χ)
    (hb : DifferentiableAt ℝ B (χ p)) (u : TangentSpace I p) :
    mfderiv I J V p u = fderiv ℝ B (χ p) (differential hχ hp u) := by
  have he := hv.mfderiv_eq («I» := I) (I' := J)
  have hc := (contMDiffAt_of_mem_maximalAtlas hχ hp).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hb.mdifferentiableAt hc,mfderiv_eq_fderiv] at he
  exact DFunLike.congr_fun he u

theorem position_deriv (hχ : χ ∈ maximalAtlas I ∞ Sphere) (hp : p ∈ χ.source)
    (u : TangentSpace I p) :
    fderiv ℝ (position χ) (χ p) (differential hχ hp u) = tangentIncl p u := by
  symm
  apply chart_deriv (V := Subtype.val) hχ hp
  · filter_upwards [χ.open_source.mem_nhds hp] with q hq
    rw [Function.comp_apply,position,χ.left_inv hq]
  · exact ((smooth_position hχ).contDiffAt (χ.open_target.mem_nhds (χ.map_source hp))).differentiableAt
      (by simp)

theorem metric_deriv (hχ : χ ∈ maximalAtlas I ∞ Sphere) (hx : x ∈ χ.target)
    (u v w : ChartPlane) :
    fderiv ℝ (coefficients χ roundMetric) x u v w =
      ⟪fderiv ℝ (position χ) x v,fderiv ℝ (fderiv ℝ (position χ)) x u w⟫ +
      ⟪fderiv ℝ (fderiv ℝ (position χ)) x u v,fderiv ℝ (position χ) x w⟫ := by
  let G := coefficients χ roundMetric
  let V := fun a y => fderiv ℝ (position χ) y a
  have he : (fun y => G y v w) =ᶠ[𝓝 x] fun y => ⟪V v y,V w y⟫ :=
    (χ.open_target.eventually_mem hx).mono fun _ hy => round_coefficients hχ hy v w
  have hg := (((R).chart_metric hχ).smooth.contDiffAt (χ.open_target.mem_nhds hx)).differentiableAt
    (by simp)
  have hp := (((smooth_position hχ).contDiffAt (χ.open_target.mem_nhds hx)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)
  have hd (a : ChartPlane) : DifferentiableAt ℝ (V a) x := (Chart.hasFDerivAt_eval hp.hasFDerivAt a).differentiableAt
  have hv (a : ChartPlane) : fderiv ℝ (V a) x u = fderiv ℝ (fderiv ℝ (position χ)) x u a :=
    DFunLike.congr_fun (Chart.hasFDerivAt_eval hp.hasFDerivAt a).fderiv u
  have h₀ : fderiv ℝ (fun y => G y v w) x u = fderiv ℝ G x u v w :=
    DFunLike.congr_fun (Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hg.hasFDerivAt v) w).fderiv u
  rw [he.fderiv_eq,Coercivity.inner_deriv (hd v) (hd w),hv,hv] at h₀
  exact h₀.symm

theorem lower (hχ : χ ∈ maximalAtlas I ∞ Sphere) (hx : x ∈ χ.target) (u v w : ChartPlane) :
    ⟪fderiv ℝ (position χ) x (Chart.christoffel (coefficients χ roundMetric) x u v),
      fderiv ℝ (position χ) x w⟫ =
      ⟪fderiv ℝ (fderiv ℝ (position χ)) x u v,fderiv ℝ (position χ) x w⟫ := by
  have h := (smooth_position hχ).contDiffAt (χ.open_target.mem_nhds hx)
  have hs := (h.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (by simp)
  have he (a b) : fderiv ℝ (fderiv ℝ (position χ)) x a b =
      fderiv ℝ (fderiv ℝ (position χ)) x b a := hs.eq a b
  refine (round_coefficients hχ hx _ _).symm.trans ?_
  rw [((R).chart_metric hχ).christoffel_lower hx,metric_deriv hχ hx,metric_deriv hχ hx,
    metric_deriv hχ hx]
  simp only [he,real_inner_comm]
  ring

def cartesian (Y : TangentField ChartPlane Sphere) (p : Sphere) : Space :=
  tangentIncl p (Y p)

theorem orthogonal (p : Sphere) (v : TangentSpace I p) : ⟪p.val,tangentIncl p v⟫ = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← Angular.planeAt_eq]
  exact (identifyPlane p v).property

theorem cartesian_tangent (Y : TangentField ChartPlane Sphere) (p : Sphere) :
    ⟪p.val,cartesian Y p⟫ = 0 := orthogonal p (Y p)

def rep (χ : OpenPartialHomeomorph Sphere ChartPlane) (Y : TangentField ChartPlane Sphere)
    (x : ChartPlane) : Space := fderiv ℝ (position χ) x (vectorCoords χ Y x)

theorem germ (hχ : χ ∈ maximalAtlas I ∞ Sphere) (hp : p ∈ χ.source)
    (Y : TangentField ChartPlane Sphere) : cartesian Y =ᶠ[𝓝 p] rep χ Y ∘ χ := by
  filter_upwards [χ.open_source.mem_nhds hp] with y hy
  rw [Function.comp_apply,rep,Atlas.vectorCoords_apply hχ hy,position_deriv hχ hy]
  rfl

variable {X Y : TangentField ChartPlane Sphere} {U : Set Sphere}

theorem cartesian_smooth (hY : ContMDiffAt I (I).tangent ∞ (T% Y) p) :
    ContMDiffAt I J ∞ (cartesian Y) p := by
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source ChartPlane p
  have hy := (Atlas.vectorCoords_regularAt_iff hχ hp (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mpr hY
  have he := ((smooth_position hχ).contDiffAt ((chartAt ChartPlane p).open_target.mem_nhds
    ((chartAt ChartPlane p).map_source hp))).fderiv_right (m := ∞) (by simp)
  have hb : ContDiffAt ℝ ∞ (rep (chartAt ChartPlane p) Y) (chartAt ChartPlane p p) :=
    he.clm_apply hy
  exact ((contMDiffAt_iff_contDiffAt.mpr hb).comp p
    (contMDiffAt_of_mem_maximalAtlas hχ hp)).congr_of_eventuallyEq (germ hχ hp Y)

theorem compare (hχ : χ ∈ maximalAtlas I ∞ Sphere) (hp : p ∈ χ.source)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p) (u v : TangentSpace I p) :
    ⟪tangentIncl p ((R).vectorDerivative Y p u),tangentIncl p v⟫ =
      @inner ℝ Space _ (mfderiv I J (cartesian Y) p u) (tangentIncl p v) := by
  have hx := χ.map_source hp
  have hy := Atlas.differentiableAt_vectorCoords hχ hp hY
  have he := (((smooth_position hχ).contDiffAt (χ.open_target.mem_nhds hx)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (rep χ Y) (χ p) := he.clm_apply hy
  rw [chart_deriv hχ hp (germ hχ hp Y) hb, ←position_deriv hχ hp, ←position_deriv hχ hp,
    (R).vectorDerivative_inChart hχ hp hY,map_add,inner_add_left,lower hχ hx]
  unfold rep
  rw [fderiv_clm_apply he hy]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Atlas.vectorCoords_apply hχ hp,inner_add_left]

theorem projected (hY : MDifferentiableAt I (I).tangent (T% Y) p)
    (u : TangentSpace I p) :
    identifyPlane p ((R).vectorDerivative Y p u) =
      CapArea.project p (mfderiv I J (cartesian Y) p u) := by
  apply ext_inner_right ℝ
  intro b
  obtain ⟨v,rfl⟩ := (identifyPlane p).surjective b
  change ⟪tangentIncl p ((R).vectorDerivative Y p u),tangentIncl p v⟫ =
    ⟪(CapArea.project p (mfderiv I J (cartesian Y) p u)).val,tangentIncl p v⟫
  rw [Coercivity.projected_pair (orthogonal p v)]
  exact compare (chart_mem_maximalAtlas («I» := I) p) (mem_chart_source ChartPlane p) hY u v

theorem round_connection (ho : IsOpen U) (_hX : SmoothOn X U) (hY : SmoothOn Y U)
    (hp : p ∈ U) :
    identifyPlane p ((R).cov X Y p) =
      CapArea.project p (mfderiv I J (cartesian Y) p (X p)) :=
  projected ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)) (X p)

theorem levi_civita (ho : IsOpen U) : IsLeviCivitaOn (R).cov roundMetric U :=
  (R).isLeviCivitaOn ho

end Curvature.Initial.RoundConnection
