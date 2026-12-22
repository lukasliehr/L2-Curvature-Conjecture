import Curvature.Optical.Transported.Regular
import Curvature.Optical.ClosedData.Regular

/-!
# Time derivatives of the section coordinates and the Gram matrix

For `st:fm113-1:transported-connection` compute the actual spacetime
derivative along the face. The derivative of the lapse multiplies the
null generator, so it drops out of every spatial pairing. Symmetry of
the paired derivative follows by differentiating orthogonality in two
spatial directions.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open ClosedData
open Along (tangent cov)
open Chart (Lin Form)
open Coarea (ExtendsAt)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {W : Set (ℝ × X)} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d W x u) {z : ℝ × X} {ρ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder a c X
local notation "U" => cylinder a c E

/-- Ambient derivative along the time parameter before projection. -/
def derivativeZ (ρ : OpenPartialHomeomorph M E) (z : ℝ × X) (v : X) :=
  cov D (P.ΦIn ρ) (d.Γ ρ) (1,0) (fun y => P.ZIn ρ y v) z

theorem derivativeZ_eq (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v : X) :
    P.derivativeZ ρ z v =
      fderivWithin ℝ P.n D z (0,v) • d.LIn ρ (P.ΦIn ρ z) +
        P.n z • P.derivativeL ρ z v := by
  have hn := ((P.smooth_n hz).regular hz.1).differentiableWithinAt (by simp)
  have he : ExtendsAt ∞ U (P.ΦIn ρ z) (d.LIn ρ) := d.LIn_ext hρ (P.mem hz) hx
  have hL := (he.regular (P.maps ρ hz.1)).differentiableWithinAt (by simp)
  have ht : tangent D (P.ΦIn ρ) (1,0) =ᶠ[𝓝[D] z] fun y => P.n y • d.LIn ρ (P.ΦIn ρ y) := by
    filter_upwards [P.near hz hx] with y hy using P.time_ΦIn hρ hy.1 hy.2
  exact (P.along hρ hz hx).scaled hn hL ht (0,v)

theorem derivativeZ_pair (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v w : X) :
    d.metricIn ρ (P.ΦIn ρ z) (P.derivativeZ ρ z v) (P.ZIn ρ z w) =
      P.n z * P.formIn ρ z v w := by
  rw [P.derivativeZ_eq hρ hz hx,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,
    P.L_orthogonal hρ hz hx,mul_zero,zero_add,map_smul,smul_apply,smul_eq_mul]
  rfl

theorem derivativeZ_symm (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v w : X) :
    d.metricIn ρ (P.ΦIn ρ z) (P.derivativeZ ρ z v) (P.ZIn ρ z w) =
      d.metricIn ρ (P.ΦIn ρ z) (P.derivativeZ ρ z w) (P.ZIn ρ z v) := by
  have he (v : X) : (fun y => d.metricIn ρ (P.ΦIn ρ y) (tangent D (P.ΦIn ρ) (1,0) y)
        (P.ZIn ρ y v)) =ᶠ[𝓝[D] z] fun _ => 0 := by
    filter_upwards [P.near hz hx] with y hy
    rw [P.time_ΦIn hρ hy.1 hy.2,map_smul,smul_apply,smul_eq_mul,
      P.L_orthogonal hρ hy.1 hy.2,mul_zero]
  exact (P.along hρ hz hx).pairing_symm (1,0) (0,v) (0,w) (he v) (he w)

theorem metric_partial_in (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v w : X) :
    fderivWithin ℝ (fun y => P.γ y v w) D z (1,0) = 2 * (P.n z * P.formIn ρ z v w) := by
  have h := P.along hρ hz hx
  have he : (fun y => P.γ y v w) =ᶠ[𝓝[D] z]
      fun y => d.metricIn ρ (P.ΦIn ρ y) (P.ZIn ρ y v) (P.ZIn ρ y w) := by
    filter_upwards [P.near hz hx] with y hy using (P.metric_pair hρ hy.1 hy.2 v w).symm
  have hp : fderivWithin ℝ (fun y => d.metricIn ρ (P.ΦIn ρ y) (P.ZIn ρ y v)
      (P.ZIn ρ y w)) D z (1,0) =
      d.metricIn ρ (P.ΦIn ρ z) (P.derivativeZ ρ z v) (P.ZIn ρ z w) +
      d.metricIn ρ (P.ΦIn ρ z) (P.ZIn ρ z v) (P.derivativeZ ρ z w) :=
    h.pairing (1,0) (h.tangent_diff (0,v)) (h.tangent_diff (0,w))
  rw [he.fderivWithin_eq (he.eq_of_nhdsWithin hz.1),hp,h.symm (P.ZIn ρ z v),
    P.derivativeZ_symm hρ hz hx w v,P.derivativeZ_pair hρ hz hx,two_mul]

/-- Comparison with the intrinsic Gram matrix removes the choice of
spatial chart, including at a cap. -/
theorem metric_partial (hz : z ∈ P.domain) (v w : X) :
    fderivWithin ℝ (fun y => P.γ y v w) D z (1,0) = 2 * bilinear (P.K z) v w := by
  rw [P.K_apply]
  exact P.metric_partial_in (chart_mem_maximalAtlas (x z)) hz (mem_chart_source _ _) v w

theorem formIn_eq (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) : P.formIn ρ z = P.second z := by
  ext v w
  have h := (P.metric_partial_in hρ hz hx v w).symm.trans (P.metric_partial hz v w)
  rw [P.K_apply] at h
  exact mul_left_cancel₀ (P.n_pos hz).ne' (mul_left_cancel₀ two_ne_zero h)

theorem derivativeZ_K (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v w : X) :
    d.metricIn ρ (P.ΦIn ρ z) (P.derivativeZ ρ z v) (P.ZIn ρ z w) = bilinear (P.K z) v w := by
  rw [P.derivativeZ_pair hρ hz hx,P.formIn_eq hρ hz hx,P.K_apply]

theorem K_symm (hz : z ∈ P.domain) (v w : X) :
    bilinear (P.K z) v w = bilinear (P.K z) w v := by
  have hx := mem_chart_source E (x z)
  have hρ : chartAt E (x z) ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas _
  rw [← P.derivativeZ_K hρ hz hx v w,← P.derivativeZ_K hρ hz hx w v,
    P.derivativeZ_symm hρ hz hx]

theorem χ_symm (hz : z ∈ P.domain) (v w : X) :
    bilinear (P.χ z) v w = bilinear (P.χ z) w v := by
  have h := P.K_symm hz v w
  rw [K,SectionCurl.K_apply,SectionCurl.K_apply] at h
  exact mul_left_cancel₀ (P.n_pos hz).ne' h

theorem metric_derivative (hz : z ∈ P.domain) (v w : X) :
    HasDerivWithinAt (fun t => P.γ (t,z.2) v w) (2 * bilinear (P.K z) v w) (Icc a c) z.1 := by
  have hd := ((P.smooth_γ hz).regular hz.1).differentiableWithinAt (by simp)
  rw [← P.metric_partial hz v w]
  exact time_derivative ((hd.clm_apply (differentiableWithinAt_const v)).clm_apply
    (differentiableWithinAt_const w))

theorem compatible (hz : z ∈ P.domain) (v w : X) :
    HasDerivWithinAt (fun t => P.γ (t,z.2) v w)
      (P.γ z (P.A z v) w + P.γ z v (P.A z w)) (Icc a c) z.1 := by
  rw [P.A_apply hz,P.γ_symm hz v,P.A_apply hz,P.K_symm hz w v,← two_mul]
  exact P.metric_derivative hz v w

end Curvature.Optical.Transported
