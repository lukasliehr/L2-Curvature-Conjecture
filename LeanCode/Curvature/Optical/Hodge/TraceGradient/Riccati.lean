import Curvature.Optical.Hodge.TraceGradient.Pairing
import Curvature.Optical.SignedRiccati

/-!
# The lapse-weighted Raychaudhuri equation through both time faces

For `st:hodge:trace-gradient`, first use the vacuum trace row on the
given negative phase. The chart time velocity is nL. The two sides
then agree on the closed slab by continuity of the within derivative
and of the full shear square.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData NormalFoliation Atlas
open Sharp (X)
open SectionCurl.Commutator (D T D_smooth)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "C" => ClosedData.cylinder 0 s X
local notation "W" => ClosedData.cylinder 0 s E
local notation "S" => 𝓘(ℝ,E)
local notation "A₀" => 𝓘(ℝ,ℝ × E)
local notation "J₀" => Time.Domain.closedInterval G.d.lt

theorem h_open (ht : z.1 ∈ Ioo 0 s) (v w : X) :
    letI := tangent_finite A₀ (G.point z ht)
    bilinear (G.d.interior.chiHat (G.point z ht)) (G.openLift z ht v) (G.openLift z ht w) =
      bilinear (G.h z) v w := by
  letI := tangent_finite A₀ (G.point z ht)
  have he : (G.d.interior.screen.fibre (G.point z ht)).gamma
      (G.openLift z ht v) (G.openLift z ht w) = G.γ z v w :=
    G.d.interior.gamma_eq _ _
  rw [G.d.interior.chiHat_apply (G.point_domain ht),he,G.tau_open ht,G.chi_open ht,G.h_apply]
  ring

theorem h_norm_open (ht : z.1 ∈ Ioo 0 s) :
    G.d.interior.screen.normSq G.d.interior.chiHat (G.point z ht) = G.pair G.h G.h z := by
  letI := tangent_finite A₀ (G.point z ht)
  obtain ⟨e,he⟩ := G.ortho (inside ht)
  rw [G.d.interior.chiHat_normSq (G.point_domain ht) (G.openLift_ortho ht he),
    G.pair_eq (inside ht) he]
  simp only [Basis.map_apply,G.h_open ht,sq]

theorem tau_action (ht : z.1 ∈ Ioo 0 s) (hξ : ξ ∈ maximalAtlas S ∞ M)
    (hx : G.x z ∈ ξ.source) :
    act G.d.interior.L G.d.interior.tau (G.point z ht) =
      fderivWithin ℝ (G.d.tauIn ξ) W (G.P.ΦIn ξ z) (G.d.LIn ξ (G.P.ΦIn ξ z)) := by
  let q := G.point z ht
  have hb : q ∈ (box q.1 ξ).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩
  have hn := cylinder_nhds ξ q
  have hq := G.point_domain ht
  have he : G.d.interior.tau =ᶠ[𝓝 q] G.d.tauIn ξ ∘ box q.1 ξ := by
    filter_upwards [G.d.interior.isOpen.mem_nhds hq,(box q.1 ξ).open_source.mem_nhds hb]
      with r hr hs
    exact (G.d.tau_interior hr).symm.trans (G.d.tau_coordinates hξ (G.d.interior_mem hr) hs.2)
  have hf : DifferentiableAt ℝ (G.d.tauIn ξ) (box q.1 ξ q) :=
    (((G.d.tauIn_ext hξ (G.mem (inside ht)) hx).regular
      (G.P.maps ξ (inside ht))).contDiffAt hn).differentiableAt (by simp)
  have hL : differential (box_atlas q.1 hξ) hb (G.d.interior.L q) = G.d.LIn ξ (G.P.ΦIn ξ z) := by
    rw [box_deriv q.1 hξ]
    exact (G.d.outgoing.agrees ξ hξ q hq hx).symm
  have hm : W ∈ 𝓝 (G.P.ΦIn ξ z) := hn
  rw [act_coord (box_atlas q.1 hξ) hb he hf,hL,fderivWithin_of_mem_nhds hm]
  rfl

theorem tau_time_open (ht : z.1 ∈ Ioo 0 s) :
    D J₀ T G.τ z = G.n z * act G.d.interior.L G.d.interior.tau (G.point z ht) := by
  let ξ := chartAt E (G.x z)
  have hξ : ξ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas (G.x z)
  have hx : G.x z ∈ ξ.source := mem_chart_source _ _
  have hz := inside ht
  have hv : fderivWithin ℝ (G.P.ΦIn ξ) C z (1,0) =
      G.n z • G.d.LIn ξ (G.P.ΦIn ξ z) := G.P.time_ΦIn hξ (G.on_face hz) hx
  have hc : G.τ =ᶠ[𝓝[C] z] G.d.tauIn ξ ∘ G.P.ΦIn ξ := by
    filter_upwards [G.P.near (G.on_face hz) hx] with y hy
    exact (G.tau_lift hy.1.1).trans (G.d.tau_coordinates hξ (G.mem hy.1.1) hy.2)
  have hd := ((G.d.tauIn_ext hξ (G.mem hz) hx).regular
    (G.P.maps ξ hz)).differentiableWithinAt (by simp)
  have hΦ := (G.P.along hξ (G.on_face hz) hx).df
  change fderivWithin ℝ G.τ C z (1,0) = _
  rw [hc.fderivWithin_eq (hc.eq_of_nhdsWithin hz),fderivWithin_comp z hd hΦ
    (G.P.maps ξ) (ClosedData.unique G.d.lt z hz),ContinuousLinearMap.comp_apply,hv,
    map_smul,smul_eq_mul,G.tau_action ht hξ hx]

theorem defect_smooth : ContDiffOn ℝ ∞ G.defect C := fun _ hz => (G.defect_ext hz).regular hz

theorem raychaudhuri (hz : z ∈ C) :
    D J₀ T G.τ z = -G.n z * (1/2 * (G.τ z)^2 + G.pair G.h G.h z + G.defect z * G.τ z) := by
  have hr : ContinuousOn (fun y => -G.n y *
      (1/2 * (G.τ y)^2 + G.pair G.h G.h y + G.defect y * G.τ y)) C :=
    G.n_smooth.continuousOn.neg.mul (((continuousOn_const.mul
      (G.τ_smooth.continuousOn.pow 2)).add G.h_continuous).add
      (G.defect_smooth.continuousOn.mul G.τ_smooth.continuousOn))
  let U := Ioo 0 s ×ˢ (univ : Set X)
  have hc : z ∈ closure U := by
    rw [show U = _ from rfl,closure_prod_eq,closure_Ioo G.d.lt.ne,closure_univ]
    exact hz
  have hu : U ⊆ C := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  apply sub_eq_zero.mp
  apply ((((D_smooth (J := J₀) T G.τ_smooth).continuousOn _ hz).sub (hr _ hz)).mono hu
    ).eq_const_of_mem_closure hc
  intro y hy
  have ht := hy.1
  have hd : G.d.interior.d (G.point y ht) = G.defect y := (G.d.d_interior (G.point_domain ht)).symm
  rw [Pi.sub_apply,G.tau_time_open ht,(G.d.interior.signed_riccati (finBasis ℝ _) (G.point_domain ht)).2,
    G.tau_open ht,G.h_norm_open ht,hd]
  ring

end Curvature.Optical.Hodge.Geometry
