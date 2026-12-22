import Curvature.Optical.Cylinder.Isometry

/-!
# The orthonormal cylinder frame

Use the given inverse on the null level to differentiate the
parametrization on the closed slab. Both end sections have the
same rank as the interior sections.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Cylinder.Data

open Sharp (X)
open Sobolev (axis)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀) {z : Base}

local notation "C" => 𝓘(ℝ,Base)

set_option backward.isDefEq.respectTransparency false

theorem push_injective (hz : z ∈ domain s) : Function.Injective (A.push z) := by
  obtain ⟨U,ho,hm,ψ,hψ,hid⟩ := A.inverse z hz
  have he : ψ ∘ A.Φ =ᶠ[𝓝[domain s] z] id := by
    filter_upwards [self_mem_nhdsWithin,
      (A.smooth.continuousOn z hz).eventually (ho.mem_nhds hm)] with y hy h
    exact hid y hy h
  have hu : UniqueDiffWithinAt ℝ (domain s) z := ClosedData.unique A.time.1 _ hz
  have hc := mfderiv_comp_mfderivWithin z
    ((hψ.contMDiffAt (ho.mem_nhds hm)).mdifferentiableAt (by simp))
    ((A.smooth z hz).mdifferentiableWithinAt (by simp)) hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,he.fderivWithin_eq (he.eq_of_nhdsWithin hz),
    fderivWithin_id hu] at hc
  change Function.Injective (mfderivWithin C I A.Φ (domain s) z)
  intro v w h
  exact (DFunLike.congr_fun hc v).trans
    ((congrArg (mfderiv I C ψ (A.Φ z)) h).trans (DFunLike.congr_fun hc w).symm)

theorem lift_injective (hz : z ∈ domain s) : Function.Injective (A.lift z) := by
  intro v w he
  exact congrArg Prod.snd (A.push_injective hz he)

theorem γ_symm (z : Base) (v w : X) : A.γ z v w = A.γ z w v :=
  A.metric.symm (A.Φ z) (A.lift z v) (A.lift z w)

theorem h_symm (z : Base) (v w : Base) : A.h z v w = A.h z w v := by
  rw [A.h_apply,A.h_apply,A.γ_symm]
  ring

private theorem unit_pair (G : Chart.Form X) (v : X) (hv : 0 < G v v) :
    G ((√(G v v))⁻¹ • v) ((√(G v v))⁻¹ • v) = 1 := by
  rw [map_smul G,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_inv,
      ← sq,Real.sq_sqrt hv.le,inv_mul_cancel₀ hv.ne']

private theorem orthogonal_pair (G : Chart.Form X) (hG : ∀ v w, G v w = G w v)
    (hp : ∀ v, v ≠ 0 → 0 < G v v) :
    let x := axis (0 : Fin 2)
    let y := axis (1 : Fin 2)
    let a := (√(G x x))⁻¹ • x
    let w := y - G y a • a
    let c := (√(G w w))⁻¹ • w
    G a a = 1 ∧ G a c = 0 ∧ G c a = 0 ∧ G c c = 1 := by
  intro x y a w c
  have hx : x ≠ 0 := by
    intro he
    have hc := congrArg (fun v : X => v 0) he
    simp [x,axis] at hc
  have haa : G a a = 1 := unit_pair G x (hp x hx)
  have hw : w ≠ 0 := by
    intro he
    have hc := congrArg (fun v : X => v 1) he
    simp [w,a,x,y,axis] at hc
  have hwa : G w a = 0 := by
    rw [show w = y - G y a • a from rfl,map_sub,sub_apply,map_smul G,smul_apply,
      haa,smul_eq_mul,mul_one,sub_self]
  have hca : G c a = 0 := by
    rw [show c = (√(G w w))⁻¹ • w from rfl,map_smul G,smul_apply,hwa,smul_zero]
  exact ⟨haa,(hG _ _).trans hca,hca,unit_pair G w (hp w hw)⟩

theorem positive_spatial (p : M) (Y : TangentSpace I p) (hY : g p (A.T p) Y = 0)
    (hy : Y ≠ 0) : 0 < g p Y Y := by
  have H := A.metric.observer_positive (A.T_unit p) hy
  rw [Observer.form_apply] at H
  change 0 < g p Y Y + 2 * g p Y (A.T p) * g p Y (A.T p) at H
  rwa [A.metric.symm p Y (A.T p),hY,mul_zero,add_zero] at H

theorem screen_valid (p : M) : (A.screen p).Valid := by
  refine ⟨A.metric.symm p,A.T_unit p,A.N_unit p,A.N_spatial p,?_⟩
  intro v hv
  exact A.positive_spatial p v v.property.1 (fun h => hv (Subtype.ext h))

theorem γ_pos (hz : z ∈ domain s) (v : X) (hv : v ≠ 0) : 0 < A.γ z v v :=
  A.positive_spatial (A.Φ z) (A.lift z v) (A.T_lift hz v)
    ((map_ne_zero_iff _ (A.lift_injective hz)).mpr hv)

theorem h_pos (hz : z ∈ domain s) (v : Base) (hv : v ≠ 0) : 0 < A.h z v v := by
  have hn : 0 < A.n z := lapse_pos (A.timelike _)
  rw [h_apply,mul_assoc,← sq]
  by_cases h : v.2 = 0
  · have hv' : v.1 ≠ 0 := fun he => hv (Prod.ext he h)
    rw [h,map_zero,add_zero]
    positivity
  exact add_pos_of_nonneg_of_pos (by positivity) (A.γ_pos hz _ h)

def liftEquiv (hz : z ∈ domain s) : X ≃ₗ[ℝ] (A.screen (A.Φ z)).plane := by
  letI := tangent_finite I (A.Φ z)
  let R := (A.lift z).toLinearMap.codRestrict _ (A.lift_screen hz)
  have hi : Function.Injective R :=
    fun _ _ he => A.lift_injective hz (congrArg Subtype.val he)
  have hd : finrank ℝ X = finrank ℝ (A.screen (A.Φ z)).plane := by
    rw [(A.screen_valid _).finrank_plane,tangent_finrank («I» := I),A.dim,
      finrank_euclideanSpace_fin]
  exact LinearEquiv.ofBijective R
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := R) hd).mp hi⟩

theorem identify_onto (hz : z ∈ domain s) (Y : TangentSpace I (A.Φ z))
    (hY : g (A.Φ z) (A.T (A.Φ z)) Y = 0) : ∃ v, A.identify z v = Y := by
  let S := A.screen (A.Φ z)
  obtain ⟨v,hv⟩ := (A.liftEquiv hz).surjective ((A.screen_valid _).project Y)
  have he : A.lift z v = S.proj Y := congrArg Subtype.val hv
  have ht : S.flat S.T Y = 0 := hY
  have hn : 0 < A.n z := lapse_pos (A.timelike _)
  refine ⟨((A.n z)⁻¹ * S.flat S.N Y,v),?_⟩
  change (A.n z * ((A.n z)⁻¹ * S.flat S.N Y)) • S.N + A.lift z v = Y
  rw [mul_inv_cancel_left₀ hn.ne',he,S.proj_apply,ht,zero_smul,add_zero,add_sub_cancel]

theorem axes_ortho (hz : z ∈ domain s) (i j : Fin 2) :
    A.γ z (A.axes z i) (A.axes z j) = if i = j then 1 else 0 := by
  obtain ⟨ha,hac,hca,hc⟩ := orthogonal_pair (A.γ z) (A.γ_symm z) (A.γ_pos hz)
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hac
  · exact hca
  · exact hc

theorem frame_ortho (hz : z ∈ domain s) (i j : Fin 3) :
    A.h z (A.frame z i) (A.frame z j) = if i = j then 1 else 0 := by
  have hn : 0 < A.n z := lapse_pos (A.timelike _)
  rw [A.h_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [frame,generator,A.axes_ortho hz,Ne.symm (Fin.succ_ne_zero _)]
  field_simp

theorem spatialFrame_ortho (hz : z ∈ domain s) (i j : Fin 3) :
    g (A.Φ z) (A.spatialFrame i z) (A.spatialFrame j z) = if i = j then 1 else 0 :=
  (A.identify_isometry hz _ _).trans (A.frame_ortho hz i j)

def frameBasis (hz : z ∈ domain s) : Basis (Fin 3) ℝ Base :=
  basisOfLinearIndependentOfCardEqFinrank (b := A.frame z)
    (Fintype.linearIndependent_iff.mpr fun t ht i => by
      have he := congrArg (A.h z (A.frame z i)) ht
      simpa only [map_sum,map_smul,A.frame_ortho hz,smul_eq_mul,mul_ite,mul_one,mul_zero,
        Fintype.sum_ite_eq,map_zero] using he)
    (by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin,Fintype.card_fin])

theorem frameBasis_apply (hz : z ∈ domain s) (i : Fin 3) :
    A.frameBasis hz i = A.frame z i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) i

end Curvature.Optical.Cylinder.Data
