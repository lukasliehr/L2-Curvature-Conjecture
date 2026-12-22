import Curvature.Optical.Hodge.TraceGradient.Transport
import Curvature.Optical.Negative.Torsion

/-!
# Scalar acceleration as a transported section differential

For `st:fd112-2:d-gradient`, first differentiate the optical lapse
along nL in a product chart. Mixed scalar derivatives commute on
the closed slab. The covector connection contributes the positive
error term in the decomposition of the differential of n d.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData NormalFoliation Atlas
open Sharp (X)
open Sharp.Frame (basis SlabField)
open SectionCurl.Commutator (D T D_smooth D_time D_space mixed)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "C" => ClosedData.cylinder 0 s X
local notation "W" => ClosedData.cylinder 0 s E
local notation "S" => 𝓘(ℝ,E)
local notation "J₀" => Time.Domain.closedInterval G.d.lt

def logB := Real.log ∘ G.b
def Pd := G.kappa - G.zeta
def Gd : SlabField 0 1 := fun z => G.n z • G.dot G.χ G.Pd z

theorem logB_smooth : ContDiffOn ℝ ∞ G.logB C := by
  intro z hz
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  exact (G.restrict_ext hξ hz hx (f := G.logB) (G.d.log_b_ext hξ (G.mem hz) hx)
    (fun _ hw hw' => congrArg Real.log (G.d.bIn_eq hξ (G.mem hw) hw').symm)).regular hz

theorem logB_action (ht : z.1 ∈ Ioo 0 s) (hξ : ξ ∈ maximalAtlas S ∞ M)
    (hx : G.x z ∈ ξ.source) :
    act G.d.interior.L (Real.log ∘ G.d.interior.b) (G.point z ht) =
      fderivWithin ℝ (Real.log ∘ G.d.bIn ξ) W (G.P.ΦIn ξ z)
        (G.d.LIn ξ (G.P.ΦIn ξ z)) := by
  let q := G.point z ht
  have hb : q ∈ (box q.1 ξ).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩
  have hn := cylinder_nhds ξ q
  have hq := G.point_domain ht
  have he : Real.log ∘ G.d.interior.b =ᶠ[𝓝 q] (Real.log ∘ G.d.bIn ξ) ∘ box q.1 ξ := by
    filter_upwards [G.d.interior.isOpen.mem_nhds hq,(box q.1 ξ).open_source.mem_nhds hb]
      with r hr hs
    exact congrArg Real.log ((G.d.b_interior hr).symm.trans
      (G.d.bIn_eq hξ (G.d.interior_mem hr) hs.2).symm)
  have hf : DifferentiableAt ℝ (Real.log ∘ G.d.bIn ξ) (box q.1 ξ q) :=
    (((G.d.log_b_ext hξ (G.mem (inside ht)) hx).regular
      (G.P.maps ξ (inside ht))).contDiffAt hn).differentiableAt (by simp)
  have hL : differential (box_atlas q.1 hξ) hb (G.d.interior.L q) = G.d.LIn ξ (G.P.ΦIn ξ z) := by
    rw [box_deriv q.1 hξ]
    exact (G.d.outgoing.agrees ξ hξ q hq hx).symm
  have hm : W ∈ 𝓝 (G.P.ΦIn ξ z) := hn
  rw [act_coord (box_atlas q.1 hξ) hb he hf,hL,fderivWithin_of_mem_nhds hm]
  rfl

theorem logB_time_open (ht : z.1 ∈ Ioo 0 s) :
    D J₀ T G.logB z = -(G.n z * G.defect z) := by
  let ξ := chartAt E (G.x z)
  have hξ : ξ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas (G.x z)
  have hx : G.x z ∈ ξ.source := mem_chart_source _ _
  have hz := inside ht
  have hv : fderivWithin ℝ (G.P.ΦIn ξ) C z (1,0) =
      G.n z • G.d.LIn ξ (G.P.ΦIn ξ z) := G.P.time_ΦIn hξ (G.on_face hz) hx
  have hc : G.logB =ᶠ[𝓝[C] z] (Real.log ∘ G.d.bIn ξ) ∘ G.P.ΦIn ξ := by
    filter_upwards [G.P.near (G.on_face hz) hx] with y hy
    exact congrArg Real.log (G.d.bIn_eq hξ (G.mem hy.1.1) hy.2).symm
  have hd := ((G.d.log_b_ext hξ (G.mem hz) hx).regular
    (G.P.maps ξ hz)).differentiableWithinAt (by simp)
  have hΦ := (G.P.along hξ (G.on_face hz) hx).df
  have hh : G.d.interior.d (G.point z ht) = G.defect z := (G.d.d_interior (G.point_domain ht)).symm
  change fderivWithin ℝ G.logB C z (1,0) = _
  rw [hc.fderivWithin_eq (hc.eq_of_nhdsWithin hz),fderivWithin_comp z hd hΦ
    (G.P.maps ξ) (ClosedData.unique G.d.lt z hz),ContinuousLinearMap.comp_apply,hv,
    map_smul,smul_eq_mul,← G.logB_action ht hξ hx,G.d.interior.L_log_b (G.point_domain ht),hh,mul_neg]

theorem logB_time (hz : z ∈ C) :
    D J₀ T G.logB z = -(G.n z * G.defect z) := by
  let U := Ioo 0 s ×ˢ (univ : Set X)
  have hc : z ∈ closure U := by
    rw [show U = _ from rfl,closure_prod_eq,closure_Ioo G.d.lt.ne,closure_univ]
    exact hz
  have hu : U ⊆ C := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  apply sub_eq_zero.mp
  apply ((((D_smooth (J := J₀) T G.logB_smooth).continuousOn _ hz).sub
    ((G.n_smooth.continuousOn.mul G.defect_smooth.continuousOn).neg _ hz)).mono hu
    ).eq_const_of_mem_closure hc
  exact fun _ hy => sub_eq_zero.mpr (G.logB_time_open hy.1)

theorem Pd_eq : G.Pd = -dP G.logB := by
  rw [Pd,zeta]
  exact sub_add_cancel_left _ _

theorem Pd_partial (hz : z ∈ C) (v : X) :
    derivWithin (fun t => oneFormEquiv X (G.Pd (t,z.2)) v) (Icc 0 s) z.1 =
      oneFormEquiv X (dP (G.n * G.defect) z) v := by
  let V := SectionCurl.Commutator.Z v
  have he : EqOn (fun t => oneFormEquiv X (G.Pd (t,z.2)) v)
      (fun t => -D J₀ V G.logB (t,z.2)) (Icc 0 s) := by
    intro t ht
    dsimp only
    rw [G.Pd_eq,Pi.neg_apply,map_neg,LinearMap.neg_apply,dP_eval]
    exact congrArg Neg.neg (D_space (J := J₀) G.logB_smooth (z := (t,z.2)) (ClosedData.mem ht) v).symm
  have hh := D_time (D_smooth (J := J₀) V G.logB_smooth) hz
  have hd : HasDerivWithinAt (fun t => oneFormEquiv X (G.Pd (t,z.2)) v)
      (-D J₀ T (D J₀ V G.logB) z) (Icc 0 s) z.1 := hh.neg.congr_of_mem he hz.1
  have hf : SectionCurl.Commutator.slice (D J₀ T G.logB) z.1 =
      -SectionCurl.Commutator.slice (G.n * G.defect) z.1 :=
    funext fun _ => G.logB_time (ClosedData.mem hz.1)
  rw [hd.derivWithin (uniqueDiffOn_Icc G.d.lt z.1 hz.1),mixed G.logB_smooth hz,dP_eval,
    D_space (D_smooth (J := J₀) T G.logB_smooth) hz v,hf,fderiv_neg,neg_apply,neg_neg]

theorem Gd_apply (hz : z ∈ C) (u : X) :
    oneFormEquiv X (G.Gd z) u = oneFormEquiv X (G.Pd z) (G.A z u) := by
  obtain ⟨e,he⟩ := G.ortho hz
  rw [Gd,map_smul,LinearMap.smul_apply,smul_eq_mul,G.dot_eq hz he,Finset.mul_sum]
  conv_rhs => rw [← e.sum_repr (G.A z u)]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he.coord,ContinuousLinearMap.toBilinForm_apply,G.P.A_apply (G.on_face hz),G.P.K_apply,
    χ,G.P.χ_apply,mul_assoc]

theorem gradient_defect (hz : z ∈ C) :
    dP (G.n * G.defect) z = G.Dt G.Pd z + G.Gd z := by
  apply (oneFormEquiv X).injective
  apply basis.ext
  intro i
  rw [map_add,LinearMap.add_apply,Dt,G.P.Dt_dual,G.Pd_partial hz,G.Gd_apply hz,sub_add_cancel]

end Curvature.Optical.Hodge.Geometry
