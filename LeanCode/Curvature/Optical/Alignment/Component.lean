import Curvature.Optical.Alignment.Data
import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.PhaseSlab.MetricRule
import Curvature.Strategy.Provisional.JointPhase

/-!
# The frame components of the angular derivative of the normal

The identity of Lemma `st:fd115-3:component-identity` for `S > 0`. For a screen vector X the slab
formula for `𝐃_XW` is paired with `E_i`. The terms along `N` and `L = T + N` combine to
`-θ(X,W)N^i`, because `E_i` is spatial. The derivative of `E_i` is expanded in the common frame. The
components of a covariant tensor in an orthonormal frame of the slice are bounded by its observer
length.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt identifyPlane)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Observer (OrthoFrame)
open Strategy.Provisional

variable {Λ S : ℝ}

/-- A smooth field of vectors in the Cartesian labels is smooth in all charts of the slab. -/
theorem smoothVector_space {J : Time.Domain} {Y : ℝ × Space → ℝ × Space}
    (hY : ContDiffOn ℝ ∞ Y (Slab.side J.carrier Space)) : SmoothVector J Y := fun χ hχ => by
  have hs := (contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)).comp
    (contDiff_snd (𝕜 := ℝ) (E := ℝ)).contDiffOn fun z (hz : z ∈ region J χ) => hz.2.2
  have hd := (contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas hχ)).fderiv_of_isOpen
    (m := ∞) χ.open_source (by simp)
  have h : ContDiffOn ℝ ∞ (fun z : ℝ × Space => Y (z.1,χ.symm z.2)) (region J χ) :=
    hY.comp (contDiff_fst.contDiffOn.prodMk hs) fun z hz => ⟨hz.1.1,mem_univ _⟩
  refine h.fst.prodMk ?_
  refine ((hd.comp hs fun z hz => χ.map_target hz.2.2).clm_apply h.snd).congr fun z _ => ?_
  change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ (χ.symm z.2)) (Y (z.1,χ.symm z.2)).2 = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- The components in an orthonormal frame of the slice are controlled by the observer length. -/
theorem slice_components_le {J : Time.Domain} (D : NormalSlab J Space Space) {p : ℝ × Space}
    (hp : p.1 ∈ J.carrier) {c : Basis (Fin 3) ℝ Space}
    (hc : OrthoFrame (D.slice p).toBilinForm c) (F : (ℝ × Space) [×2]→L[ℝ] ℝ) :
    ∑ I : Fin 3 × Fin 3, F ![((0:ℝ),c I.1),((0:ℝ),c I.2)] ^ 2 ≤ PhaseSlab.size D p F ^ 2 := by
  obtain ⟨b,-,hs,hb⟩ := PhaseSlab.adapted_frame D hp hc
  let ι : Fin 3 × Fin 3 ↪ (Fin 2 → Fin 4) := ⟨fun I => ![I.1.succ,I.2.succ],fun I I' h =>
    Prod.ext (Fin.succ_injective _ (congrFun h 0)) (Fin.succ_injective _ (congrFun h 1))⟩
  rw [PhaseSlab.size_sq D hp hb]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ι)
    fun I => sq_nonneg _)
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  refine congrArg (fun m => F m ^ 2) (funext fun i => ?_)
  fin_cases i
  · exact (hs I.1).symm
  · exact (hs I.2).symm

namespace Background

variable (B : Background Λ S) (σ : Sign) (θ : Sphere) (v : planeAt θ) {p : Event}

/-- The components `w_i = g(W,E_i)` in the common spatial frame. -/
def comp (i : Fin 3) (q : Event) : ℝ := B.g q (B.W σ θ v q) (B.frame q i.succ).2

/-- The components `N^i = g(N,E_i)`. -/
def normalComp (i : Fin 3) (q : Event) : ℝ := B.g q (B.datum.V σ q θ) (B.frame q i.succ).2

section Point
variable (hp : p.1 ∈ Icc 0 S)
include hp

theorem mem_slab : p ∈ Lapse.slab S := ⟨hp,mem_univ _⟩

/-- On the slab the angular derivative of the unit normal is spatial. -/
theorem W_slab : (B.datum.phase σ).W p θ ((identifyPlane θ).symm v) = (0,B.W σ θ v p) := by
  have hV := (normal_angle B.datum σ hp θ).mdifferentiableAt (by simp)
  have hN : (B.datum.phase σ).N p = ContinuousLinearMap.inr ℝ ℝ Space ∘ B.datum.V σ p :=
    funext fun ν => B.datum.phase_N hp
  have h : angularD ((B.datum.phase σ).N p) θ v = (0,B.W σ θ v p) := by
    rw [hN]
    refine (Dispersive.angularD_comp
      (ContinuousLinearMap.inr ℝ ℝ Space).differentiableAt hV v).trans ?_
    rw [ContinuousLinearMap.fderiv]
    rfl
  rw [← h]
  refine Eq.trans ?_ (congrArg (angularD ((B.datum.phase σ).N p) θ)
    ((identifyPlane θ).apply_symm_apply v))
  exact (Dispersive.angularD_apply _ θ _).symm

/-- A spatial vector in the common frame. -/
theorem spatial_expand (u : Space) :
    ((0:ℝ),u) = ∑ j : Fin 3, B.g p u (B.frame p j.succ).2 • B.frame p j.succ := by
  have h := ScreenRules.frame_expand (g := fun _ : Space => B.g p)
    (E := fun j _ => (B.frame p j.succ).2) (x := 0) (fun i l => B.spatial_ortho (mem_slab hp) i l) u
  refine Eq.trans (congrArg (Prod.mk (0:ℝ)) h.symm) ?_
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [B.frame_succ (mem_slab hp) j]; exact smul_zero _).symm
  · rw [Prod.snd_sum]
    rfl

theorem comp_metric (i : Fin 3) : B.datum.slab.metric p
    ((B.datum.phase σ).W p θ ((identifyPlane θ).symm v)) (B.frame p i.succ) =
      B.comp σ θ v i p := by
  rw [W_slab B σ θ v hp,B.frame_succ (mem_slab hp) i]
  refine (Lapse.Fields.metric_apply B.toFields p _ _).trans ?_
  change -(B.n p)^2 * 0 * 0 + B.comp σ θ v i p = _
  rw [mul_zero,zero_add]

end Point

theorem slab_W_smooth : SmoothVector B.times
    fun q => (B.datum.phase σ).W q θ ((identifyPlane θ).symm v) :=
  (PositivePhase.comp_W (chart_mem_maximalAtlas θ) (PositivePhase.preferred_angle (mem_univ θ))
    ((identifyPlane θ).symm v)).regular (PositivePhase.preferred_angle (mem_univ θ))

theorem frame_smooth (i : Fin 4) : ContDiffOn ℝ ∞ (fun q => B.frame q i) (Lapse.slab S) :=
  Lapse.Framed.regular (B.smooth_e i)

theorem comp_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (B.comp σ θ v i) (Lapse.slab S) :=
  (((Lapse.Framed.regular B.smooth_g).clm_apply
    (Buffer.vector_contDiff (B.slab_W_smooth σ θ v)).snd).clm_apply
    (B.frame_smooth i.succ).snd).congr fun q hq =>
      congrArg (fun w : Space => B.g q w (B.frame q i.succ).2)
        (congrArg Prod.snd (W_slab B σ θ v hq.1)).symm

/-- The differential of a slab function along a spatial vector is its slice differential. -/
theorem slice_fderiv {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) {p : Event}
    (hp : p.1 ∈ Icc 0 S) (u : Space) :
    fderiv ℝ (fun x => f (p.1,x)) p.2 u = fderivWithin ℝ f (Lapse.slab S) p (0,u) := by
  have h := ((hf p (mem_slab hp)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h₁ := h.comp p.2 ((hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasFDerivWithinAt
    (s := univ)) fun x _ => (⟨hp,mem_univ _⟩ : (p.1,x) ∈ Lapse.slab S)
  exact DFunLike.congr_fun (hasFDerivWithinAt_univ.mp h₁).fderiv u

section Identity
variable (hp : p.1 ∈ Icc 0 S)
include hp

/-- The derivative of the frame, paired with W, in terms of the connection arrays. -/
theorem frame_pair (i : Fin 3) (u : Space) : B.datum.slab.metric p
    ((B.datum.phase σ).W p θ ((identifyPlane θ).symm v))
      (B.datum.slab.cov p (fun q => B.frame q i.succ) (0,u)) =
    ∑ j : Fin 3, ∑ l : Fin 3, B.g p u (B.frame p j.succ).2 *
      spatialArray B.toFields (j,l,i) p * B.comp σ θ v l p := by
  have hz := mem_slab hp
  have hc (j l : Fin 3) : B.datum.slab.metric p (B.frame p l.succ)
      (B.datum.slab.cov p (fun q => B.frame q i.succ) (B.frame p j.succ)) =
        spatialArray B.toFields (j,l,i) p := by
    refine Eq.trans ?_ (B.conn_eq hz j.succ l.succ i.succ).symm
    refine (((B.datum.phase σ).laws hp (mem_univ θ)).symm _ _).trans ?_
    exact congrArg (fun a : ℝ × Space →L[ℝ] ℝ × Space =>
      B.metric p (a (B.frame p j.succ)) (B.frame p l.succ)) (B.product_cov p _)
  conv_lhs => rw [spatial_expand B hp u,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,smul_eq_mul]
  conv_lhs => rw [W_slab B σ θ v hp,spatial_expand B hp (B.W σ θ v p),map_sum,sum_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,smul_apply,smul_eq_mul,hc j l]
  change _ * (B.comp σ θ v l p * _) = _
  ring

/-- The identity of `st:fd115-3:component-identity` for `S > 0`. -/
theorem component_slab (i : Fin 3) {u : Space} (hu : B.g p u (B.datum.V σ p θ) = 0) :
    fderiv ℝ (fun x => B.comp σ θ v i (p.1,x)) p.2 u =
      B.shear σ θ v p ![(0,u),(B.datum.phase σ).proj p θ (B.frame p i.succ)] -
        kappaField B.datum σ θ p ![(0,u)] * B.comp σ θ v i p -
        B.g p u (B.W σ θ v p) * zetaField B.datum σ θ p
          ![(B.datum.phase σ).proj p θ (B.frame p i.succ)] -
        (chiField B.datum σ θ p ![(0,u),(0,B.W σ θ v p)] +
          secondField B.datum σ θ p ![(0,u),(0,B.W σ θ v p)]) * B.normalComp σ θ i p +
      ∑ j : Fin 3, ∑ l : Fin 3, B.g p u (B.frame p j.succ).2 *
        spatialArray B.toFields (j,l,i) p * B.comp σ θ v l p := by
  have hz := mem_slab hp
  let P := B.datum.phase σ
  have hl := P.laws hp (mem_univ θ)
  have hX : P.proj p θ (0,u) = (0,u) := by
    refine (B.datum.phase_proj hp _).trans (Prod.ext rfl ?_)
    change u - B.g p (B.datum.V σ p θ) u • B.datum.V σ p θ = u
    rw [B.symmetric p hz,hu,zero_smul,sub_zero]
  have h₁ := metric_rule B.datum.slab (B.slab_W_smooth σ θ v)
    (smoothVector_space (B.frame_smooth i.succ)) hp ((0:ℝ),u)
  have h₂ : fderiv ℝ (fun x => B.comp σ θ v i (p.1,x)) p.2 u =
      diff B.times (fun q => B.datum.slab.metric q
        (P.W q θ ((identifyPlane θ).symm v)) (B.frame q i.succ)) p (0,u) := by
    rw [slice_fderiv (B.comp_smooth σ θ v i) hp]
    exact DFunLike.congr_fun (fderivWithin_congr (fun (q : Event) (hq : q ∈ Lapse.slab S) =>
      (comp_metric B σ θ v hq.1 i).symm) (comp_metric B σ θ v hp i).symm) _
  have ht : B.datum.slab.metric p (B.datum.slab.T p) (B.frame p i.succ) = 0 := by
    refine (B.normal p (B.frame p i.succ)).trans ?_
    rw [B.frame_succ hz i]
    exact mul_zero _
  have hn : B.datum.slab.metric p (P.N p θ) (B.frame p i.succ) = B.normalComp σ θ i p := by
    rw [show P.N p θ = (0,B.datum.V σ p θ) from B.datum.phase_N hp,B.frame_succ hz i]
    refine (Lapse.Fields.metric_apply B.toFields p _ _).trans ?_
    change -(B.n p)^2 * 0 * 0 + B.normalComp σ θ i p = _
    rw [mul_zero,zero_add]
  have hg : B.datum.slab.metric p (0,u) (P.W p θ ((identifyPlane θ).symm v)) =
      B.g p u (B.W σ θ v p) := by
    rw [W_slab B σ θ v hp]
    refine (Lapse.Fields.metric_apply B.toFields p _ _).trans ?_
    change -(B.n p)^2 * 0 * 0 + B.g p u (B.W σ θ v p) = _
    rw [mul_zero,zero_add]
  have hs (a : ℝ × Space →L[ℝ] ℝ) : B.datum.slab.metric p (B.datum.slab.sharp p a)
      (B.frame p i.succ) = a (B.frame p i.succ) := hl.sharp_pair a _
  have hd : P.dchi p θ ((identifyPlane θ).symm v) (0,u) (B.frame p i.succ) =
      B.shear σ θ v p ![(0,u),P.proj p θ (B.frame p i.succ)] :=
    (P.dchi_right hp (mem_univ θ) _ _ _).symm
  have hζ : (P.jet p θ).zeta (B.frame p i.succ) =
      zetaField B.datum σ θ p ![P.proj p θ (B.frame p i.succ)] := (hl.zeta_proj _).symm
  refine h₂.trans (h₁.trans ?_)
  rw [frame_pair B σ θ v hp i u,P.section_W hp (mem_univ θ) _ hX]
  congr 1
  rw [map_sub,map_sub,map_sub,map_sub,sub_apply,sub_apply,sub_apply,sub_apply,map_smul,map_smul,
    map_smul,map_smul,smul_apply,smul_apply,smul_apply,smul_apply,hs,hs,hd,hζ,hg,hn,
    comp_metric B σ θ v hp i,show P.L p θ = B.datum.slab.T p + P.N p θ from rfl,map_add,add_apply,
    ht,hn,W_slab B σ θ v hp]
  simp only [smul_eq_mul]
  change _ = _ - (P.jet p θ).kappa (0,u) * _ - _ - ((P.jet p θ).chi (0,u) (0,B.W σ θ v p) +
    (P.jet p θ).eta (0,u) (0,B.W σ θ v p)) * _
  ring

end Identity
end Background
end Curvature.Optical.Alignment
