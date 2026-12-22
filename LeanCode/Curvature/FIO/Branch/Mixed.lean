import Curvature.FIO.Branch.Regularity

/-!
# Mixed matrices and the frequency gradient

Definition 26.2 and Lemma 26.3 (`st:fio-b:homogeneous-setting`,
`st:fio-b:regularization`). Identify the mixed bilinear form with
the derivative of the frequency gradient via Riesz duality. In
particular, the chosen cutoff constant controls the deviation
of that derivative from the identity.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

theorem commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → X → E} (hf : ContDiffOn ℝ ∞ (fun z : X × X => f z.1 z.2) Ω)
    (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ (f y) ξ) x =
      (fderiv ℝ (fun η => fderiv ℝ (fun y => f y η) x) ξ).flip := by
  let L := ContinuousLinearMap.inl ℝ X X
  let R := ContinuousLinearMap.inr ℝ X X
  let A := (ContinuousLinearMap.compL ℝ X (X × X) E).flip L
  let B := (ContinuousLinearMap.compL ℝ X (X × X) E).flip R
  let u := fun z : X × X => f z.1 z.2
  let I := fun η : X => (x,η)
  let J := fun y : X => (y,ξ)
  have hp : (x,ξ) ∈ Ω := ⟨trivial,hξ⟩
  have hc : ContDiffAt ℝ ∞ u (x,ξ) := hf.contDiffAt (open_Ω.mem_nhds hp)
  have hd := ((hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt I R ξ := hasFDerivAt_prodMk_right x ξ
  have hj : HasFDerivAt J L x := hasFDerivAt_prodMk_left x ξ
  have ha : (fun η => fderiv ℝ (fun y => f y η) x) =ᶠ[𝓝 ξ] A ∘ ((fderiv ℝ u) ∘ I) := by
    filter_upwards [hi.continuousAt.preimage_mem_nhds (open_Ω.mem_nhds hp)] with η hη
    have hh := (hf.contDiffAt (open_Ω.mem_nhds hη)).differentiableAt (by simp)
    exact (hh.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x η)).fderiv
  have hb : (fun y => fderiv ℝ (f y) ξ) =ᶠ[𝓝 x] B ∘ ((fderiv ℝ u) ∘ J) := by
    filter_upwards [hj.continuousAt.preimage_mem_nhds (open_Ω.mem_nhds hp)] with y hy
    have hh := (hf.contDiffAt (open_Ω.mem_nhds hy)).differentiableAt (by simp)
    exact (hh.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right (𝕜 := ℝ) y ξ)).fderiv
  rw [ha.fderiv_eq (𝕜 := ℝ),hb.fderiv_eq (𝕜 := ℝ),
    (A.hasFDerivAt.comp ξ (hd.comp ξ hi)).fderiv,(B.hasFDerivAt.comp x (hd.comp x hj)).fderiv]
  ext v w
  exact (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (by simp) (v,0) (0,w)

def identityForm : Forms := (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap

theorem identityForm_apply (ξ x : X) : identityForm ξ x = ⟪x,ξ⟫ := real_inner_comm x ξ

namespace Data
variable (d : Data) (σ : Sign) (N : Scale)

theorem x_deriv (x ξ : X) :
    fderiv ℝ (fun y => d.Φ σ N y ξ) x =
      identityForm ξ + fderiv ℝ (fun y => d.V σ N y ξ) x := by
  have hd := ((d.smooth_V_x σ N ξ).differentiable (by simp) x).hasFDerivAt
  have he : (fun y => d.Φ σ N y ξ) = fun y => identityForm ξ y + d.V σ N y ξ := by
    simp only [Φ,identityForm_apply]
  rw [he]
  exact ((identityForm ξ).hasFDerivAt.add hd).fderiv

theorem mixed_Φ (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    mixed (d.Φ σ N) x ξ - identityForm = mixed (d.V σ N) x ξ := by
  have hs : ContDiffOn ℝ ∞ (fun η => fderiv ℝ (fun y => d.V σ N y η) x) ({0}ᶜ : Set X) :=
    (spatial_smooth (f := d.V σ N) (d.smooth_V σ N)).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ h => ⟨trivial,h⟩
  have hd := (hs.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hξ)).differentiableAt
    (by simp)
  rw [mixed,funext (d.x_deriv σ N x),(identityForm.hasFDerivAt.fun_add hd.hasFDerivAt).fderiv]
  exact add_sub_cancel_left identityForm (mixed (d.V σ N) x ξ)

theorem mixed_φ (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    mixed (d.φ σ) x ξ - identityForm = mixed (d.W σ) x ξ := by
  have he : d.Φ σ ⊤ = d.φ σ := funext fun y => funext (d.Φ_top σ y)
  have hv : d.V σ ⊤ = d.W σ := by ext; simp [V]
  rw [← he,← hv,d.mixed_Φ σ ⊤ x hξ]

theorem κ₀_eq : d.κ₀ = sSup {a : ℝ | ∃ (σ : Sign) (x ξ : X), ξ ≠ 0 ∧
    a = ‖mixed (d.φ σ) x ξ - identityForm‖} := by
  unfold κ₀ profileNorm
  congr 1
  ext a
  constructor
  · rintro ⟨σ,x,ξ,hξ,rfl⟩
    exact ⟨σ,x,ξ,hξ,by rw [d.mixed_φ σ x hξ]; rfl⟩
  · rintro ⟨σ,x,ξ,hξ,rfl⟩
    exact ⟨σ,x,ξ,hξ,by rw [d.mixed_φ σ x hξ]; rfl⟩

theorem Y_derivative {ξ : X} (hξ : ξ ≠ 0) (x : X) :
    ‖fderiv ℝ (d.Y σ N ξ) x - ContinuousLinearMap.id ℝ X‖ ≤ d.κ := by
  let A := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let G := fun y => fderiv ℝ (d.V σ N y) ξ
  have he : d.Y σ N ξ = id + (A ∘ G) := by
    funext y
    rw [Pi.add_apply,Y,d.ξ_deriv σ N y hξ,map_add,LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hs : ContDiff ℝ ∞ G := (frequency_smooth (f := d.V σ N) (d.smooth_V σ N)).comp_contDiff
    (contDiff_id.prodMk contDiff_const) fun _ => ⟨trivial,hξ⟩
  have hd := A.hasFDerivAt.comp x ((hs.differentiable (by simp) x).hasFDerivAt)
  have hh : fderiv ℝ G x = (mixed (d.V σ N) x ξ).flip :=
    commute (f := d.V σ N) (d.smooth_V σ N) x hξ
  rw [he,((hasFDerivAt_id (𝕜 := ℝ) x).add hd).fderiv,add_sub_cancel_left,hh]
  refine ContinuousLinearMap.opNorm_le_bound _ d.κ_nonneg fun u => ?_
  change ‖(InnerProductSpace.toDual ℝ X).symm ((mixed (d.V σ N) x ξ).flip u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [ContinuousLinearMap.opNorm_flip]
  exact d.mixed_V σ N x hξ

end Data
end Curvature.FIO.Branch
