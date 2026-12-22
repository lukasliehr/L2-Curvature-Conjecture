import Curvature.Optical.BroadFace.Forms
import Curvature.Optical.ClosedData.Extensions

/-!
# The broad-face fields in a fixed product chart

For `st:fd096-1:acceleration-potential`, both slots of the two second
forms and the free slot of the mixed acceleration are evaluated on
the actual transported tangent map. The coordinate formulas hold
through either time cap.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BroadFace.Chart

open ClosedData
open Sharp (X)
open Tensor (oneFormEquiv)
open Coarea (ExtendsAt)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} (H : Chart s Λ E M) {χ : OpenPartialHomeomorph M E} {z : ℝ × X}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder 0 s X
local notation "W" => cylinder 0 s E

theorem proj_Z (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (u : X) :
    H.d.projIn χ (H.transport.ΦIn χ z) (H.transport.ZIn χ z u) = H.transport.ZIn χ z u :=
  (H.d.screenIn hχ (H.mem hz) hx).proj_eq (H.transport.ZIn_mem hχ (H.on_face hz) hx u)

theorem kP_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (u v : X) :
    bilinear (H.kP z) u v = H.d.kPIn χ (H.transport.ΦIn χ z)
      (H.transport.ZIn χ z u) (H.transport.ZIn χ z v) := by
  rw [H.kP_apply,H.d.k_coordinates hχ (H.mem hz).1 hx,H.d.kPIn_apply,
    H.proj_Z hχ hz hx,H.proj_Z hχ hz hx,H.transport.ZIn_apply hχ (H.on_face hz) hx,
    H.transport.ZIn_apply hχ (H.on_face hz) hx]
  rfl

theorem chi_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (u v : X) :
    bilinear (H.χ z) u v = H.d.chiIn χ (H.transport.ΦIn χ z)
      (H.transport.ZIn χ z u) (H.transport.ZIn χ z v) := by
  rw [BroadFace.Chart.χ,H.transport.χ_apply,← H.transport.formIn_eq hχ (H.on_face hz) hx,
    H.d.chiIn_apply,H.proj_Z hχ hz hx,H.proj_Z hχ hz hx]
  rfl

theorem scalar_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) {f : ℝ × X → ℝ} {g : ℝ × E → ℝ}
    (hg : ExtendsAt ∞ W (H.transport.ΦIn χ z) g)
    (he : ∀ y ∈ D, H.x y ∈ χ.source → f y = g (H.transport.ΦIn χ y)) (u : X) :
    fderiv ℝ (fun y => f (z.1,y)) z.2 u =
      fderivWithin ℝ g W (H.transport.ΦIn χ z) (H.transport.ZIn χ z u) := by
  have hc : f =ᶠ[𝓝[D] z] g ∘ H.transport.ΦIn χ := by
    filter_upwards [H.transport.near (H.on_face hz) hx] with y hy using he y hy.1.1 hy.2
  have hg' := (hg.regular (H.transport.maps χ hz)).differentiableWithinAt (by simp)
  have hΦ := (H.transport.along hχ (H.on_face hz) hx).df
  have hf := (hg'.comp z hΦ (H.transport.maps χ)).congr_of_eventuallyEq hc (he z hz hx)
  rw [(slice_fderiv hz.1 hf).fderiv,hc.fderivWithin_eq (hc.eq_of_nhdsWithin hz),
    fderivWithin_comp z hg' hΦ (H.transport.maps χ) (unique H.d.lt z hz)]
  rfl

theorem dn_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (u : X) :
    fderiv ℝ (fun y => H.n (z.1,y)) z.2 u =
      fderivWithin ℝ (H.d.ambient.lapseIn χ) W (H.transport.ΦIn χ z) (H.transport.ZIn χ z u) :=
  H.scalar_chart hχ hz hx (f := H.n)
    (H.d.lapse_ext χ hχ _ (H.mem hz).1 hx)
    (fun y _ hy => (H.d.lapseIn_eq (p := H.Φ y) hy).symm) u

theorem kappa_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (u : X) :
    oneFormEquiv X (H.kappa z) u =
      H.d.kappaIn χ (H.transport.ΦIn χ z) (H.transport.ZIn χ z u) := by
  rw [H.kappa_apply,H.d.k_coordinates hχ (H.mem hz).1 hx,H.d.kappaIn_apply,
    H.proj_Z hχ hz hx,H.transport.ZIn_apply hχ (H.on_face hz) hx,Transported.ΦIn,
    H.d.VIn_eq hχ (H.mem hz) hx]
  rfl

theorem v_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D) (hx : H.x z ∈ χ.source) (u : X) :
    oneFormEquiv X (H.v z) u =
      H.d.vIn χ (H.transport.ΦIn χ z) (H.transport.ZIn χ z u) := by
  rw [v,dP_apply,vIn,dPIn,ContinuousLinearMap.comp_apply,H.proj_Z hχ hz hx]
  exact H.scalar_chart hχ hz hx (f := Real.log ∘ H.n) (g := Real.log ∘ H.d.ambient.lapseIn χ)
    (H.d.log_n_ext hχ (H.mem hz) hx)
    (fun y _ hy => congrArg Real.log (H.d.lapseIn_eq (p := H.Φ y) hy).symm) u

theorem kappaBar_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (u : X) :
    oneFormEquiv X (H.kappaBar z) u =
      H.d.kappaBarIn χ (H.transport.ΦIn χ z) (H.transport.ZIn χ z u) := by
  rw [kappaBar,Pi.sub_apply,map_sub,LinearMap.sub_apply,H.kappa_chart hχ hz hx,H.v_chart hχ hz hx]
  rfl

end Curvature.Optical.BroadFace.Chart
