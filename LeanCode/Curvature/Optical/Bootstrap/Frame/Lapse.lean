import Curvature.Optical.Bootstrap.Prefix.Positive
import Curvature.Optical.Massive.Setting

/-!
# Restriction of lapse derivatives to the transported faces

The lifted γ-dual of the section differential is the orthogonal
projection of the spatial gradient. Positivity on the difference
gives the comparison pointwise, at both time faces as well.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Branch

open Sharp (X)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Heat.Parameter (Time)
open Tensor (oneFormEquiv)
open BroadFace.Chart (dP)

variable {K₀ s t η h z : ℝ} {σ : Sign} {w₀ : Sphere} {p : Heat.Profiles}
    (B : Branch K₀ s σ w₀) {q : PlaneEvent}

local notation "D" => ClosedData.cylinder 0 s X
local notation "S" => 𝓘(ℝ,Space)

theorem n_smooth : Slab.Smooth (Icc 0 s) B.d.ambient.n := by
  intro q hq
  exact Coarea.ExtendsAt.germ_iff.mp
    (B.d.lapse_ext _ (chart_mem_maximalAtlas q.2) q hq (mem_chart_source Space q.2))

theorem face_differential (z : ℝ) (hq : q ∈ D) (v : X) :
    let G := B.chart z
    let V := gradient S (B.d.ambient.h q.1) (fun y => B.d.ambient.n (q.1,y)) (B.face z q)
    oneFormEquiv X (dP G.n q) v =
      B.d.ambient.h q.1 (B.face z q) V (G.Z q v) := by
  intro G V
  have hn := (B.n_smooth.spatial hq.1).differentiable (by simp) (B.face z q)
  have hx : DifferentiableAt ℝ (fun y => B.face z (q.1,y)) q.2 :=
    (((B.slice_smooth hq.1).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)) q.2
  rw [BroadFace.Chart.dP_apply]
  unfold V
  rw [(B.d.riemannian _ hq.1).toSmoothMetric.gradient_pairing]
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  unfold BroadFace.Chart.Z Transported.Z
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun (hn.hasFDerivAt.comp q.2 hx.hasFDerivAt).fderiv v

theorem gradient_le (z : ℝ) (hq : q ∈ D) :
    let G := B.chart z
    G.length (dP G.n) q ≤ B.spatialLength (G.Φ q) := by
  intro G
  let x := B.face z q
  let g := B.d.ambient.h q.1 x
  let V := gradient S (B.d.ambient.h q.1) (fun y => B.d.ambient.n (q.1,y)) x
  let F := oneFormEquiv X (dP G.n q)
  let L := (G.P q.1).riemannian.flat q.2
  let u := L.symm F
  let Y : TangentSpace S x := G.Z q u
  have h₀ : g V Y = F u := (B.face_differential z hq u).symm
  have h₁ : g Y Y = F u := by
    change G.γ q u u = _
    rw [← G.P_g hq.1]
    exact DFunLike.congr_fun (L.apply_symm_apply F) u
  have h₂ : g Y V = F u := ((B.d.riemannian _ hq.1).symm _ _ _).trans h₀
  have h₃ : 0 ≤ g (V-Y) (V-Y) := by
    by_cases hv : V-Y = 0
    · simp [hv]
    exact ((B.d.riemannian _ hq.1).positive _ _ hv).le
  rw [map_sub g,sub_apply,map_sub,map_sub,h₀,h₁,h₂] at h₃
  change Tensor.metricNorm L (dP G.n q) ≤ √(g V V)
  rw [Tensor.metricNorm,Tensor.metricPair_oneForm]
  exact Real.sqrt_le_sqrt (show F u ≤ g V V by linarith only [h₃])

variable {B} (A : B.Bounds z p h η)
include A

theorem Bounds.differential :
    let G := B.chart z
    eLpNorm (G.length (dP G.n)) ⊤ (Sharp.slab s) ≤ ENNReal.ofReal (K₀*η) := by
  intro G
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,Sharp.slab_closed]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
  rw [Real.enorm_of_nonneg (show 0 ≤ G.length (dP G.n) q from Real.sqrt_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal (B.gradient_le z hq)).trans
    ((le_iSup₂_of_le (G.Φ q) (G.mem hq).1 le_rfl).trans (le_self_add.trans A.lapse))

omit A in
theorem hodge_gradient (z : ℝ) (hq : q ∈ D) :
    let G := B.geometry z
    G.length (dP G.n) q ≤ B.spatialLength (G.Φ q) := by
  intro G
  have he : G.flat q = ((B.chart z).P q.1).riemannian.flat q.2 := by
    apply LinearEquiv.ext
    intro v
    apply LinearMap.ext
    intro w
    rw [G.flat_apply hq]
    change _ = ((B.chart z).P q.1).g q.2 v w
    rw [(B.chart z).P_g hq.1]
    rfl
  rw [Hodge.Geometry.length,he]
  exact B.gradient_le z hq

theorem Bounds.slice_differential (t : Time s) :
    eLpNorm (fun y => (B.geometry z).length (dP (B.geometry z).n) (t,y)) 2
      ((B.geometry z).area t) ≤ ENNReal.ofReal (K₀*η) := by
  have h₁ :
      eLpNorm (fun y => B.spatialLength ((B.geometry z).Φ (t,y))) 2
        ((B.geometry z).area t) ≤ ENNReal.ofReal (K₀*η) := by
    have hh := A.lapse
    rw [lapseSize] at hh
    refine le_trans ?_ (le_add_self.trans hh)
    exact le_iSup_of_le t (le_trans le_self_add le_self_add)
  refine le_trans (eLpNorm_mono fun y => ?_) h₁
  rw [Real.norm_of_nonneg (show 0 ≤ (B.geometry z).length _ _ from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ B.spatialLength _ from Real.sqrt_nonneg _)]
  exact hodge_gradient (B := B) z (ClosedData.mem t.property)

theorem Bounds.leaf_differential (H : Hodge.Setting s Space Space)
    (he : H.toGeometry = B.geometry z) :
    H.leafSup 2 (H.list (dP H.n)) ≤ ENNReal.ofReal (K₀*η) := by
  refine iSup₂_le fun t ht => ?_
  have h₁ := A.slice_differential ⟨t,ht⟩
  rw [← he] at h₁
  refine le_trans (eLpNorm_mono fun y => ?_) h₁
  rw [← H.list_length _ (ClosedData.mem ht)]
  exact le_abs_self _

theorem Bounds.rho :
    eLpNorm (B.geometry z).ρ 2 (B.areaSlab z) ≤ ENNReal.ofReal (√2 * (K₀*η)) := by
  have hn : ∀ᵐ q ∂B.areaSlab z, (2:ℝ)⁻¹ ≤ (B.geometry z).n q ∧ (B.geometry z).n q ≤ 2 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    rw [Sharp.slab_closed]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
    have hh := B.lapse _ ((B.geometry z).mem hq).1
    rw [← one_div (2:ℝ)]
    exact ⟨hh.1,hh.2.trans one_le_two⟩
  have hb := (Sharp.Frame.norm_bounds (by norm_num : (0:ℝ) < 2) hn (B.geometry z).ρ 2).2
  rw [ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow] at hb
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact hb.trans (mul_le_mul_right (le_trans (le_trans (le_trans le_add_self le_self_add)
    le_self_add) A.flux) _)

end Curvature.Optical.Bootstrap.Branch
