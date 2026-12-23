import Curvature.Geometry.SlabMetric.Basic
import Curvature.Optical.NormalizedPhase.Velocity
import Curvature.Optical.PhaseSlab.SecondForm
import Curvature.Optical.HessianProjection.Setting
import Curvature.ScalarRegion.ClosedCuts.Germs
import Curvature.TransportCap.Charts

/-!
# Local extensions of the fields of an optical phase

For `st:PIV-B2:setting`. On `J × ℝ³` the fields `T, N, L` and `b` of a phase have local smooth
extensions at every point of the slab, the time faces included. The slab metric of the product
manifold `J × ℝ³` is `slabMetric`, and it has the covariant derivative of the normal product.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open Angular (Space Sphere ChartPlane)
open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Chart (Form Lin)
open NormalData (Event)
open Slab (side)

variable {J : Time.Domain} (D : NormalSlab J Space Space)

/-- The metric of the normal product as a slab metric on the manifold `J × ℝ³`. -/
def slabMetric : SlabMetric J where
  n := D.n
  h := D.slice
  smooth_n := TransportCap.lapse_regular D
  smooth_h := TransportCap.slice_regular D
  n_pos hp := D.positive _ hp.1 _
  h_symm hp := slice_symm D hp.1
  h_pos hp _ hv := slice_pos D hp.1 hv

theorem slab_metric (p : Event) : (slabMetric D).metric p = D.metric p := rfl

theorem slab_T (p : Event) : (slabMetric D).T p = D.T p := rfl

/-- The two covariant derivatives agree. -/
theorem slab_cov (Y : Event → Event) (p : Event) : (slabMetric D).cov Y p = D.cov p Y :=
  ContinuousLinearMap.ext fun X => (D.cov_space Y X).symm

theorem unique_side (D : NormalSlab J Space Space) : UniqueDiffOn ℝ (side J.carrier Space) :=
  (slabMetric D).unique

variable {D}

/-! ### Extensions -/

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → F}

theorem germ_of_smooth (h : Slab.Smooth J.carrier f) {p : Event} (hp : p.1 ∈ J.carrier) :
    ScalarRegion.Germ (side J.carrier Space) p f := by
  obtain ⟨U,g,ho,hz,hg,he⟩ := Slab.germ_iff.mp (h p ⟨hp,mem_univ _⟩)
  exact ⟨g,U,ho,hz,hg,he⟩

theorem smooth_of_germ (h : ∀ p : Event, p.1 ∈ J.carrier →
    ScalarRegion.Germ (side J.carrier Space) p f) : Slab.Smooth J.carrier f := fun p hp => by
  obtain ⟨g,U,ho,hz,hg,he⟩ := h p hp.1
  exact Slab.germ_iff.mpr ⟨U,g,ho,hz,hg,he⟩

theorem smooth_inv {f : Event → ℝ} (h : Slab.Smooth J.carrier f)
    (h₀ : ∀ p : Event, p.1 ∈ J.carrier → f p ≠ 0) :
    Slab.Smooth J.carrier fun p => (f p)⁻¹ := fun p hp =>
  (h p hp).postcomp hp isOpen_ne (h₀ p hp.1) (contDiffOn_id.inv fun _ hx => hx)

end Extension

variable (P : PositivePhase D ChartPlane (univ : Set Sphere)) (θ : Sphere)

theorem phase_smooth : Slab.Smooth J.carrier (P.phase θ) := fun p hp => by
  have h := P.smooth (chartAt Space p.2) (chart_mem_maximalAtlas _) (chartAt ChartPlane θ)
    (chart_mem_maximalAtlas θ) p.1 hp.1 p.2 (mem_chart_source _ _) θ
    ⟨mem_chart_source _ _,mem_univ _⟩
  have h₁ := h.precomp (a := fun z : ℝ × Space => (z.1,z.2,chartAt ChartPlane θ θ)) (p := p)
    isOpen_univ (mem_univ _) (by fun_prop) fun z hz => ⟨hz.1,mem_univ _⟩
  refine h₁.congr (.of_forall fun z => ?_)
  exact congrArg (fun ν => P.u (z.1,z.2,ν))
    ((chartAt ChartPlane θ).left_inv (mem_chart_source ChartPlane θ))

theorem T_smooth : Slab.Smooth J.carrier D.T := smooth_of_germ fun p hp => by
  have hn := germ_of_smooth (smooth_inv (TransportCap.lapse_regular D)
    fun p hp => (D.positive p.1 hp p.2).ne') hp
  have h := (ScalarRegion.Germ.const (S := side J.carrier Space) (p := p)
    (ContinuousLinearMap.inl ℝ ℝ Space)).apply hn
  exact h

theorem rate_smooth : Slab.Smooth J.carrier fun p => D.rate p (P.phase θ) :=
  smooth_of_germ fun p hp => by
    have hd := (germ_of_smooth (phase_smooth P θ) hp).derivative (unique_side D)
    obtain ⟨g,U,ho,hz,hg,he⟩ := hd.apply (germ_of_smooth (T_smooth (D := D)) hp)
    exact ⟨g,U,ho,hz,hg,fun q hq => (he hq).trans
      (diff_T (P.smooth_phase (mem_univ θ)) hq.1.1)⟩

theorem b_smooth : Slab.Smooth J.carrier fun p => P.b p θ :=
  smooth_inv (rate_smooth P θ) fun p hp => (P.positive p hp θ (mem_univ θ)).ne'

theorem gradU_smooth : Slab.Smooth J.carrier fun p => P.gradU p θ :=
  smooth_of_germ fun p hp => by
    have hd := (germ_of_smooth (phase_smooth P θ) hp).derivative (unique_side D)
    have hx := (ScalarRegion.Germ.const (S := side J.carrier Space) (p := p)
      ((ContinuousLinearMap.compL ℝ Space Event ℝ).flip (.inr ℝ ℝ Space))).apply hd
    have hi : ScalarRegion.Germ (side J.carrier Space) p fun q => (D.slice q).inverse := by
      refine germ_of_smooth (f := fun q => (D.slice q).inverse) (fun q hq => ?_) hp
      refine (TransportCap.slice_regular D q hq).postcomp (a := ContinuousLinearMap.inverse) hq
        (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := Space) (F := Lin Space ℝ))
        (slice_invertible hq.1) fun B hB => ?_
      exact (show B.IsInvertible from hB).contDiffAt_map_inverse.contDiffWithinAt
    obtain ⟨g,U,ho,hz,hg,he⟩ := hi.apply hx
    exact ⟨g,U,ho,hz,hg,fun q hq => (he hq).trans
      (PositivePhase.grad_diff (P.smooth_phase (mem_univ θ)) hq.1.1).symm⟩

theorem normal_smooth : Slab.Smooth J.carrier fun p => PhaseSlab.normal P p θ :=
  smooth_of_germ fun _ hp =>
    ((germ_of_smooth (b_smooth P θ) hp).smul (germ_of_smooth (gradU_smooth P θ) hp)).neg

theorem N_smooth : Slab.Smooth J.carrier fun p => P.N p θ := smooth_of_germ fun p hp =>
  (ScalarRegion.Germ.const (S := side J.carrier Space) (p := p)
    (ContinuousLinearMap.inr ℝ ℝ Space)).apply (germ_of_smooth (normal_smooth P θ) hp)

theorem L_smooth : Slab.Smooth J.carrier fun p => P.L p θ := smooth_of_germ fun _ hp =>
  (germ_of_smooth (T_smooth (D := D)) hp).add (germ_of_smooth (N_smooth P θ) hp)

end Curvature.Optical.Canonical
