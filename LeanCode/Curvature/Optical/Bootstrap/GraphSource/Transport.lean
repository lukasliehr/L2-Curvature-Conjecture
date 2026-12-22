import Curvature.Optical.Bootstrap.GraphSource.Interior
import Curvature.Optical.Potential.Geometry.Parallel

/-!
# Time derivative of the incoming curvature components

For `st:fd113-1:graph-source`, read the projected one-form in a fixed
product chart near an interior point. The time derivative of its
parallel test column supplies the Christoffel correction. The velocity
of the chart is nL, which accounts for the single lapse factor.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open ClosedData NormalFoliation
open Sharp (X Cutoff)
open Tensor (oneFormEquiv)
open Heat (Profiles)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} {ξ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "V" => ℝ × E
local notation "W" => ClosedData.cylinder 0 s E
local notation "D" => ClosedData.cylinder 0 s X

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem projected_coordinates (d : ClosedData 0 s E M) {q : times 0 s × M}
    (hξ : ξ ∈ maximalAtlas S ∞ M) (hq : includeInterior q ∈ d.Ω) (hx : q.2 ∈ ξ.source)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ V}
    {F : Tensor.Field V (times 0 s × M) 0 1} (hF : d.interior.screen.IsForm b F) :
    ∃ K : V → V →L[ℝ] ℝ, Coarea.ExtendsAt ∞ W (coords ξ (includeInterior q)) K ∧
      (∀ r : times 0 s × M, includeInterior r ∈ d.Ω → ∀ hr : r.2 ∈ ξ.source,
        ∀ v, oneFormEquiv _ (F r) v = K (coords ξ (includeInterior r)) (ClosedData.linear hξ hr v)) ∧
      (∀ u, let w := coords ξ (includeInterior q)
        K w (d.projIn ξ w u) = K w u) := by
  let ψ := box q.1 ξ
  have ha := box_atlas q.1 hξ
  have hm : q ∈ ψ.source := by unfold ψ; rw [box_source]; exact ⟨mem_univ _,hx⟩
  let K := fun z : V => ∑ i, Tensor.inChart b ψ F Fin.elim0 ![i] z •
    (b.dualBasis i).toContinuousLinearMap
  have he (r : times 0 s × M) (hr : r.2 ∈ ξ.source) (v) :
      oneFormEquiv _ (F r) v = K (coords ξ (includeInterior r)) (ClosedData.linear hξ hr v) := by
    have hr' : r ∈ ψ.source := by unfold ψ; rw [box_source]; exact ⟨mem_univ _,hr⟩
    have hd : Atlas.differential ha hr' v = ClosedData.linear hξ hr v := box_deriv q.1 hξ hr' v
    change _ = K (ψ r) _
    rw [← hd,← Tensor.evaluation_sum (Atlas.coordinateBasis ha hr' b)]
    unfold K
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Tensor.inChart_apply b ha hr',Tensor.oneForm_component,Tensor.dual_coordinateBasis]
    rfl
  refine ⟨K,⟨K,_,ψ.isOpen_inter_preimage_symm d.interior.isOpen,?_,?_,fun _ _ => rfl⟩,
    fun r _ => he r,?_⟩
  · exact ⟨ψ.map_source hm,show includeInterior (ψ.symm (ψ q)) ∈ d.Ω by
      rw [ψ.left_inv hm]; exact hq⟩
  · exact ContDiffOn.sum fun i _ => (hF.1 ψ ha Fin.elim0 ![i]).smul contDiffOn_const
  · intro u
    obtain ⟨v,rfl⟩ := (ClosedData.linear hξ hx).surjective u
    dsimp only
    erw [← d.proj_coordinates hξ (d.interior_mem hq) hx,d.proj_interior hq,
      ← he q hx,← he q hx,d.interior.screen.one_project hF hq]

private theorem projected_entry {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Y →L[ℝ] ℝ) (P : Y →L[ℝ] Y) (hP : ∀ u, K (P u) = K u)
    (n a : ℝ) (v w : Y) (hv : P (v + n • w) = 0) :
    K v + n * a = n * (a - K w) := by
  have hp := hP (v + n • w)
  rw [hv,map_zero,map_add,map_smul,smul_eq_mul] at hp
  linarith only [hp]

private theorem frame_deriv (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}
    (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D) (hx : H.x z ∈ ξ.source)
    {K : V → V →L[ℝ] ℝ} (hK : Coarea.ExtendsAt ∞ W (H.transport.ΦIn ξ z) K)
    (hP : ∀ u, let w := H.transport.ΦIn ξ z
      K w (H.d.projIn ξ w u) = K w u) (i : Fin 2) :
    HasDerivWithinAt (fun r => K (H.transport.ΦIn ξ (r,z.2)) (H.columnIn H.frame ξ i (r,z.2)))
      (H.n z * H.d.gradOneIn ξ K (H.transport.ΦIn ξ z)
        (H.d.LIn ξ (H.transport.ΦIn ξ z)) (H.columnIn H.frame ξ i z)) (Icc 0 s) z.1 := by
  have hΦ := (H.transport.along hξ (H.on_face hz) hx).df
  have hK' := (hK.regular (H.transport.maps ξ hz)).differentiableWithinAt (by simp)
  have hc := hK'.comp z hΦ (H.transport.maps ξ)
  have hd := (H.smooth_columnIn H.frame H.frame_smooth hξ hz hx i).differentiableWithinAt
    (by simp)
  have hv : fderivWithin ℝ (H.transport.ΦIn ξ) D z (1,0) =
      H.n z • H.d.LIn ξ (H.transport.ΦIn ξ z) := H.transport.time_ΦIn hξ (H.on_face hz) hx
  refine (time_derivative (hc.clm_apply hd)).congr_deriv ?_
  rw [fderivWithin_clm_apply (ClosedData.unique H.d.lt z hz) hc hd,
    fderivWithin_comp z hK' hΦ (H.transport.maps ξ) (ClosedData.unique H.d.lt z hz)]
  simp only [gradOneIn,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,hv,map_smul,smul_apply,smul_eq_mul]
  exact projected_entry _ _ hP _ _ _ _
    (H.parallel_columnIn H.frame H.frame_smooth (fun _ hy => H.parallel hy) hξ hz hx i)

theorem betaBar_deriv {C : Cutoff} {p : Profiles} (A : SmallFace C p K₀ h η s)
    {t : ℝ} (ht : t ∈ Ioo 0 s) (x : X) (i : Fin 2) :
    let G := A.setting
    let z := (t,x)
    let f := G.d.interior
    let q := G.point z ht
    HasDerivAt (fun r => CutTrace.betaBar G i (r,x))
      (G.n z * oneFormEquiv _ (f.screen.derivative (finBasis ℝ (ℝ × Angular.Space))
        f.L f.betaBar q) (G.openLift z ht (G.e t x i)).val) t := by
  let G := A.setting
  let z := (t,x)
  let ξ₀ := chartAt Angular.Space (G.x z)
  have hξ := chart_mem_maximalAtlas (I := 𝓘(ℝ,Angular.Space)) (n := ∞) (G.x z)
  have hx := mem_chart_source Angular.Space (G.x z)
  have hq := G.point_domain (z := z) ht
  have hF := G.d.interior.isForm_betaBar (finBasis ℝ (ℝ × Angular.Space))
  obtain ⟨K,hK,he,hP⟩ := projected_coordinates G.d hξ hq hx hF
  have hd := G.d.oneDerivative_open hξ hq hx hF hK he G.d.interior.L
    (G.openLift z ht (G.e t x i))
  have hL : ClosedData.linear hξ hx (G.d.interior.L (G.point z ht)) =
      G.d.LIn ξ₀ (G.P.ΦIn ξ₀ z) := (G.d.outgoing.agrees _ hξ _ hq hx).symm
  have hc := frame_deriv A.broad (z := z) hξ (Hodge.Geometry.inside ht) hx hK hP i
  dsimp only
  erw [hd,hL,G.openLift_chart ht hξ hx]
  refine (hc.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  have hy : G.x (r,x) ∈ ξ₀.source := mem_univ _
  refine (G.betaBar_interior (z := (r,x)) hr (G.e r x i)).symm.trans ?_
  erw [he _ (G.point_domain hr) hy,G.openLift_chart hr hξ hy]
  rfl

end Curvature.Optical.Bootstrap.GraphSource
