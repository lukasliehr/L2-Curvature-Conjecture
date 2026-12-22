import Curvature.Optical.Transported.Along
import Curvature.Optical.Transported.Forms
import Curvature.Optical.ClosedData.Values

/-!
# Transported chart germs

For `st:fm113-1:transported-connection` all four parameter and
ambient coordinate identities are within the closed time slab.
The differential in a fixed spatial direction is the differential on
the section. Its image is annihilated by both the clock and the phase.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open ClosedData
open NormalFoliation (spaceL)
open Chart (Lin Form)
open Along (tangent)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {W : Set (ℝ × X)} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d W x u) {z : ℝ × X} {ρ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder a c X
local notation "U" => cylinder a c E

theorem maps (ρ : OpenPartialHomeomorph M E) : MapsTo (P.ΦIn ρ) D U :=
  fun _ hy => ClosedData.mem hy.1

theorem near (hz : z ∈ P.domain) (hx : x z ∈ ρ.source) :
    ∀ᶠ y in 𝓝[D] z, y ∈ P.domain ∧ x y ∈ ρ.source := by
  have hd : P.domain ∈ 𝓝[D] z :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (P.isOpen.mem_nhds hz.2))
  exact (eventually_mem_set.mpr hd).and
    ((P.continuous _ hz).mono_of_mem_nhdsWithin hd (ρ.open_source.mem_nhds hx))

theorem smooth_ΦIn (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain) (hx : x z ∈ ρ.source) :
    Coarea.ExtendsAt ∞ D z (P.ΦIn ρ) := by
  have ht : Coarea.ExtendsAt ∞ D z Prod.fst :=
    ⟨_,univ,isOpen_univ,mem_univ _,contDiffOn_fst,fun _ _ => rfl⟩
  exact ht.pair (P.smooth ρ hρ z hz hx)

theorem along (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain) (hx : x z ∈ ρ.source) :
    Along.At D U (P.ΦIn ρ) (d.metricIn ρ) (d.Γ ρ) z := by
  have hm := (P.mem hz).1
  refine ⟨unique d.lt,unique d.lt,hz.1,?_,P.maps ρ,(P.smooth_ΦIn hρ hz hx).regular hz.1,
    ((d.metricIn_ext hρ hm hx).regular (P.maps ρ hz.1)).differentiableWithinAt (by simp),
    ?_,d.metricIn_invertible hρ hm hx,d.Γ_apply ρ _⟩
  · rw [cylinder,interior_prod_eq,closure_prod_eq,closure_interior_Icc d.lt.ne,
      interior_univ,closure_univ]
    exact hz.1
  · have ht : (P.ΦIn ρ z).2 ∈ ρ.target := ρ.map_source hx
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt (ρ.open_target.mem_nhds ht))] with y hy hy'
    obtain ⟨q,hq,hqy⟩ := ρ.surjOn hy'
    have he : coords ρ (y.1,q) = y := Prod.ext rfl hqy
    exact he ▸ d.metricIn_symm hρ (ClosedData.mem (p := (y.1,q)) hy.1) hq

theorem dΦIn (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain) (hx : x z ∈ ρ.source)
    (v : ℝ × X) :
    tangent D (P.ΦIn ρ) v z = (v.1,fderivWithin ℝ (ρ ∘ x) D z v) := by
  have hd := ((P.smooth ρ hρ z hz hx).regular hz.1).differentiableWithinAt (by simp)
  change fderivWithin ℝ (fun y => (y.1,(ρ ∘ x) y)) D z v = _
  rw [differentiableWithinAt_fst.fderivWithin_prodMk hd (unique d.lt z hz.1),
    fderivWithin_fst (unique d.lt z hz.1)]
  rfl

theorem time_ΦIn (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain) (hx : x z ∈ ρ.source) :
    tangent D (P.ΦIn ρ) (1,0) z = P.n z • d.LIn ρ (P.ΦIn ρ z) := by
  rw [P.dΦIn hρ hz hx,P.velocity ρ hρ z hz hx,LIn,ΦIn,d.lapseIn_eq hx,
    d.VIn_eq hρ (P.mem hz) hx]
  exact Prod.ext (mul_inv_cancel₀ (P.n_pos hz).ne').symm rfl

theorem ZIn_apply (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain) (hx : x z ∈ ρ.source)
    (v : X) :
    P.ZIn ρ z v = (0,Atlas.differential hρ hx (P.Z z v)) := by
  have hd := ((P.smooth ρ hρ z hz hx).regular hz.1).differentiableWithinAt (by simp)
  let m := fun y => x (z.1,y)
  have he : HasFDerivAt (ρ ∘ m) ((fderivWithin ℝ (ρ ∘ x) D z).comp (spaceL X)) z.2 :=
    slice_fderiv hz.1.1 hd
  have hs : MDifferentiableAt 𝓘(ℝ,X) S m z.2 := by
    refine (((contMDiffAt_symm_of_mem_maximalAtlas hρ (ρ.map_source hx)).mdifferentiableAt
      (by simp)).comp z.2 he.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
    have ht : Tendsto (fun y => (z.1,y)) (𝓝 z.2) (𝓝[D] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
        Eventually.of_forall fun _ => ClosedData.mem hz.1.1⟩
    filter_upwards [ht.eventually (P.near hz hx)] with y hy using (ρ.left_inv hy.2).symm
  have hg := mfderiv_comp_apply z.2
    ((contMDiffAt_of_mem_maximalAtlas hρ hx).mdifferentiableAt (by simp)) hs v
  rw [mfderiv_eq_fderiv,he.fderiv] at hg
  change tangent D (P.ΦIn ρ) (0,v) z = _
  rw [P.dΦIn hρ hz hx]
  exact Prod.ext rfl hg

theorem metric_pair (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain) (hx : x z ∈ ρ.source)
    (v w : X) :
    d.metricIn ρ (P.ΦIn ρ z) (P.ZIn ρ z v) (P.ZIn ρ z w) = P.γ z v w := by
  rw [P.ZIn_apply hρ hz hx,P.ZIn_apply hρ hz hx,d.metricIn_apply]
  simp only [mul_zero,zero_add,NormalFoliation.Data.spatialIn,ΦIn,coords,Φ,
    Atlas.coefficients_apply hρ hx,ContinuousLinearEquiv.symm_apply_apply,P.γ_apply]

theorem dU_zero (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain) (hx : x z ∈ ρ.source)
    (v : X) : d.dUIn ρ (P.ΦIn ρ z) (P.ZIn ρ z v) = 0 := by
  have he : scalar ρ d.U ∘ P.ΦIn ρ =ᶠ[𝓝[D] z] fun _ => u := by
    filter_upwards [P.near hz hx] with q hq
    simpa only [Function.comp_apply,scalar,ΦIn,coords,Φ,ρ.left_inv hq.2] using P.level q hq.1
  have hd := he.fderivWithin_eq (𝕜 := ℝ) (he.eq_of_nhdsWithin hz.1)
  have hu : DifferentiableWithinAt ℝ (scalar ρ d.U) U (P.ΦIn ρ z) :=
    d.dUIn_has hρ (P.mem hz) hx
  rw [fderivWithin_const_apply,fderivWithin_comp z hu (P.along hρ hz hx).df (P.maps ρ)
    (unique d.lt z hz.1)] at hd
  exact DFunLike.congr_fun hd (0,v)

theorem L_orthogonal (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v : X) :
    d.metricIn ρ (P.ΦIn ρ z) (d.LIn ρ (P.ΦIn ρ z)) (P.ZIn ρ z v) = 0 := by
  have hi : (d.ambient.spatialIn ρ (P.ΦIn ρ z)).IsInvertible :=
    (d.riemannian _ hz.1.1).toSmoothMetric.chart_metric hρ |>.invertible _ (ρ.map_source hx)
  have hd := P.dU_zero hρ hz hx v
  rw [P.ZIn_apply hρ hz hx] at hd
  rw [d.metricIn_apply,P.ZIn_apply hρ hz hx]
  simp only [LIn,mul_zero,zero_add,VIn,gradientIn,map_smul,hi.self_apply_inverse,
    smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  exact mul_eq_zero_of_right _ hd

end Curvature.Optical.Transported
