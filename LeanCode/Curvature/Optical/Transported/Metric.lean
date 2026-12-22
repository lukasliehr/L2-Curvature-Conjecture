import Curvature.Optical.Transported.Derivative

/-!
# Smooth coefficients of the time connection

The spatial chart used to define χ can change with the point.
For `st:fm113-1:transported-connection` obtain a common open germ for
all entries from the time derivative of γ and the positive lapse.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open ClosedData
open Chart (Lin Form)
open Coarea (ExtendsAt)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {W : Set (ℝ × X)} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d W x u) {z : ℝ × X}

local notation "D" => cylinder a c X

theorem metric_partial_form (hz : z ∈ P.domain) :
    fderivWithin ℝ P.γ D z (1,0) = (2 * P.n z) • P.second z := by
  have hd := ((P.smooth_γ hz).regular hz.1).differentiableWithinAt (by simp)
  have hu := unique d.lt z hz.1
  ext v w
  have he := P.metric_partial hz v w
  have hv := differentiableWithinAt_const (𝕜 := ℝ) (s := D) (x := z) v
  rw [fderivWithin_clm_apply hu (hd.clm_apply hv) (differentiableWithinAt_const w),
    fderivWithin_clm_apply hu hd hv,P.K_apply] at he
  simpa only [fderivWithin_const_apply,add_apply,ContinuousLinearMap.comp_apply,zero_apply,
    map_zero,zero_add,ContinuousLinearMap.flip_apply,smul_apply,smul_eq_mul,mul_assoc] using he

theorem smooth_second (hz : z ∈ P.domain) : ExtendsAt ∞ D z P.second := by
  have hn := (P.smooth_n hz).inv hz.1 (P.n_pos hz).ne'
  have hg := (P.smooth_γ hz).derivative (unique d.lt)
  have he := (hn.pair hg).smooth_comp
    (u := fun y => ((2 : ℝ)⁻¹ * y.1) • y.2 (1,0)) hz.1
    ((contDiff_const.mul contDiff_fst).smul (contDiff_snd.clm_apply contDiff_const))
  refine Coarea.ExtendsAt.germ_iff.mpr ((Coarea.ExtendsAt.germ_iff.mp he).congr ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (P.isOpen.mem_nhds hz.2)] with y hy hw
  change ((2:ℝ)⁻¹ * (P.n y)⁻¹) • (fderivWithin ℝ P.γ D y (1,0)) = _
  rw [P.metric_partial_form ⟨hy,hw⟩,smul_smul,mul_mul_mul_comm,
    inv_mul_cancel₀ two_ne_zero,inv_mul_cancel₀ (P.n_pos ⟨hy,hw⟩).ne',one_mul,one_smul]

theorem smooth_A (hz : z ∈ P.domain) : ExtendsAt ∞ D z P.A :=
  (((P.smooth_γ hz).inverse hz.1 (P.γ_invertible hz)).pair
    ((P.smooth_n hz).pair (P.smooth_second hz))).smooth_comp
      (u := fun y : Lin (Lin X ℝ) X × ℝ × Form X => y.1.comp (y.2.1 • y.2.2)) hz.1
      (contDiff_fst.clm_comp (contDiff_snd.fst.smul contDiff_snd.snd))

theorem smooth_χ (hz : z ∈ P.domain) (i : Fin 0 → Fin 2) (j : Fin 2 → Fin 2) :
    ExtendsAt ∞ D z (fun y => Tensor.components Sharp.Frame.basis 0 2 (P.χ y) (i,j)) := by
  let b := Sharp.Frame.basis
  have he : (fun y => Tensor.components b 0 2 (P.χ y) (i,j)) =
      (fun B : Form X => B (b (j 0)) (b (j 1))) ∘ P.second := by
    funext y
    rw [χ,Tensor.components_eq_evaluate,Tensor.ofBilinear_apply]
    rfl
  change ExtendsAt ∞ D z (fun y => Tensor.components b 0 2 (P.χ y) (i,j))
  rw [he]
  exact (P.smooth_second hz).smooth_comp hz.1
    ((contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const)

end Curvature.Optical.Transported
