import Curvature.Optical.Transported.Chart

/-!
# Smoothness of the pulled back metric

In `st:fm113-1:transported-connection` each spatial chart yields
a single smooth representative for the entire Gram matrix.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open ClosedData
open NormalFoliation (spaceL)
open Chart (Lin Form)
open Coarea (ExtendsAt)

private theorem smooth_pull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContDiff ℝ ∞ (fun w : Form F × Lin X F => w.1.bilinearComp w.2 w.2) := by
  let L : Lin (Lin X (Lin F ℝ)) (Lin F (Lin X ℝ)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let M : Lin (Form X) (Form X) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact M.contDiff.comp ((L.contDiff.comp (contDiff_fst.clm_comp contDiff_snd)).clm_comp
    contDiff_snd)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {W : Set (ℝ × X)} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d W x u) {z : ℝ × X} {ρ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder a c X
local notation "U" => cylinder a c E

theorem smooth_ZIn (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain) (hx : x z ∈ ρ.source) :
    ExtendsAt ∞ D z (P.ZIn ρ) :=
  ((P.smooth_ΦIn hρ hz hx).derivative (unique d.lt)).smooth_comp
    (u := fun f : Lin (ℝ × X) (ℝ × E) => f.comp (spaceL X)) hz.1 (contDiff_id.clm_comp contDiff_const)

theorem smooth_n (hz : z ∈ P.domain) : ExtendsAt ∞ D z P.n := by
  let ρ := chartAt E (x z)
  have hρ : ρ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas (x z)
  have hx : x z ∈ ρ.source := mem_chart_source _ _
  have hn : ExtendsAt ∞ U (P.ΦIn ρ z) (d.ambient.lapseIn ρ) :=
    d.lapse_ext ρ hρ _ (P.mem hz).1 hx
  have he := hn.comp (P.smooth_ΦIn hρ hz hx) hz.1 (P.maps ρ)
  refine Coarea.ExtendsAt.germ_iff.mpr ((Coarea.ExtendsAt.germ_iff.mp he).congr ?_)
  filter_upwards [P.near hz hx] with y hy
  exact d.lapseIn_eq (χ := ρ) (p := P.Φ y) hy.2

theorem smooth_γ (hz : z ∈ P.domain) : ExtendsAt ∞ D z P.γ := by
  let ρ := chartAt E (x z)
  have hρ : ρ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas (x z)
  have hx : x z ∈ ρ.source := mem_chart_source _ _
  have hg : ExtendsAt ∞ U (P.ΦIn ρ z) (d.metricIn ρ) := d.metricIn_ext hρ (P.mem hz).1 hx
  have he := hg.comp (P.smooth_ΦIn hρ hz hx) hz.1 (P.maps ρ)
  have h := (he.pair (P.smooth_ZIn hρ hz hx)).smooth_comp hz.1 smooth_pull
  refine Coarea.ExtendsAt.germ_iff.mpr ((Coarea.ExtendsAt.germ_iff.mp h).congr ?_)
  filter_upwards [P.near hz hx] with y hy
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    P.metric_pair hρ hy.1 hy.2 v w

theorem V_Z (hz : z ∈ P.domain) (v : X) :
    d.ambient.h z.1 (x z) (d.V (P.Φ z)).2 (P.Z z v) = 0 := by
  let ρ := chartAt E (x z)
  have hρ : ρ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas (x z)
  have hx : x z ∈ ρ.source := mem_chart_source _ _
  have h := P.L_orthogonal hρ hz hx v
  rw [P.ZIn_apply hρ hz hx,d.metricIn_apply,LIn,ΦIn,d.VIn_eq hρ (P.mem hz) hx] at h
  change _ * _ * (0 : ℝ) + d.ambient.spatialIn ρ (coords ρ (P.Φ z))
      (Atlas.differential hρ hx (d.V (P.Φ z)).2) (Atlas.differential hρ hx (P.Z z v)) = 0 at h
  simpa only [mul_zero,zero_add,NormalFoliation.Data.spatialIn,coords,Φ,
    Atlas.coefficients_apply hρ hx,ContinuousLinearEquiv.symm_apply_apply] using h

end Curvature.Optical.Transported
