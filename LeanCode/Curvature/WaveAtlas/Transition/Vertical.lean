import Curvature.WaveAtlas.Transition.Reflection

/-!
# Rigidity of a clock-preserving isometry in normal labels

For `st:a15-collar:transition`, the differential sends the time
axis to itself. This follows from preservation of the clock and
the two zero-shift identities. Integrate along a vertical segment
from the fixed cap. The entire segment stays in the comparison cone.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.WaveAtlas.Transition

open Einstein
open Sobolev (axis Domain)
open Registration
open Registration.Gauge (cap cone Clock Field)
local notation "Ω" => Einstein.NormalFlow.slab


variable {O : Set X} {g h : Field} {b r D δ : ℝ} {H : Gauge.Map} {x : X}

theorem vertical (ho : IsOpen O) (hg : NormalMetric O g) (hh : NormalMetric O h)
    (K : Gauge.Comparison O b r g h D H δ) (hx : x ∈ cone b r D δ) :
    fderiv ℝ H x (axis 0) = axis 0 := by
  let L := fderiv ℝ H x
  have hs := K.domain hx
  have hx₀ := K.source hs
  have hx₁ := K.target (H.map_source hs)
  have ht (v : X) : L v 0 = v 0 := by
    simpa using clock_derivative H.open_source K.smooth (c := 1)
      (fun z hz => by rw [one_mul,K.clock hg.clock hh.clock z hz]) hs v
  have hi : Function.Injective L := by
    intro u v huv
    apply ((isMetricOn ho hg.smooth hg.units).invertible x hx₀).injective
    ext w
    rw [K.pullback x hx,K.pullback x hx]
    exact congrArg (fun z => metric h (H x) z (L w)) huv
  have hu : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp hi
  have hp (v : X) : metric h (H x) (L (axis 0)) (L v) = v 0 * (g x).val 0 0 :=
    (K.pullback x hx _ _).symm.trans (hg.time_pair hx₀ v)
  have he : (h (H x)).val 0 0 = (g x).val 0 0 := by
    obtain ⟨v,hv⟩ := hu (axis 0)
    have h₀ : v 0 = 1 := (ht v).symm.trans ((congrArg (fun z : X => z 0) hv).trans axis_time)
    have H₀ := hp v
    rw [hv,h₀,one_mul,(isMetricOn ho hh.smooth hh.units).symm _ hx₁,
      hh.time_pair hx₁,ht,axis_time,one_mul] at H₀
    exact H₀
  apply ((isMetricOn ho hh.smooth hh.units).invertible (H x) hx₁).injective
  change metric h (H x) (L (axis 0)) = _
  ext v
  obtain ⟨v,rfl⟩ := hu v
  rw [hp,hh.time_pair hx₁,ht,he]

theorem fixes_cone (ho : IsOpen O) (hg : NormalMetric O g) (hh : NormalMetric O h)
    (hD : 0 < D) (K : Gauge.Comparison O b r g h D H δ) (hx : x ∈ cone b r D δ) :
    H x = x := by
  let y := spacePart x
  let z (t : ℝ) := point t y
  let f (t : ℝ) := H (z t) - z t
  have hseg (t : ℝ) (ht : t ∈ Icc (x 0) b) : z t ∈ cone b r D δ := by
    have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) hD.le
    refine ⟨hx.1.trans_le ht.1,ht.2,?_⟩
    rw [show z t = point t y from rfl,spacePart_point,point_time]
    exact hx.2.2.trans_le (sub_le_sub_left hm r)
  have hd (t : ℝ) (ht : t ∈ Icc (x 0) b) : HasDerivAt f 0 t := by
    have hz : HasDerivAt z (axis 0) t := by
      rw [← spacetime_time]
      exact spacetime.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
    have hH := (K.smooth.contDiffAt
      (H.open_source.mem_nhds (K.domain (hseg t ht)))).differentiableAt (by simp)
    have h₀ := (hH.hasFDerivAt.comp_hasDerivAt t hz).sub hz
    rw [vertical ho hg hh K (hseg t ht),sub_self] at h₀
    exact h₀
  have hm := (convex_Icc (𝕜 := ℝ) (x 0) b).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => (show ‖deriv f t‖ ≤ 0 by rw [(hd t ht).deriv,norm_zero]))
    (right_mem_Icc.mpr hx.2.1) (left_mem_Icc.mpr hx.2.1)
  have hb : z b ∈ cap b r := by
    change point b y ∈ cap b r
    rw [Gauge.cap_point,mem_closedBall,dist_zero_right]
    exact hx.2.2.le.trans (sub_le_self _ (mul_nonneg hD.le (sub_nonneg.mpr hx.2.1)))
  have hz : z (x 0) = x := point_spacePart x
  dsimp only [f] at hm
  rw [K.fixes _ hb,sub_self,sub_zero,hz,zero_mul] at hm
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hm (norm_nonneg _)))

end Curvature.WaveAtlas.Transition
