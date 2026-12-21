import Curvature.Bel.Realization.Domain

/-!
# Regularity of the five defining functions

Lemma 19.42 (`st:fd021-1:realization`). The upper bound forces the
intersection back into the original chart. Regularity of all zero
sets is checked on the larger open domain itself.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region
open scoped RealInnerProductSpace

theorem side_derivative (R : Region) {p : ChartPoint} (hp : p.2 ≠ 0) (v : ChartSpace) :
    fderiv ℝ R.sideFunction p (0,v) = -⟪p.2,v⟫ / ‖p.2‖ := by
  have hn := (norm_pos_iff.mpr hp).ne'
  have hs : HasFDerivAt (@Prod.snd ℝ ChartSpace) (ContinuousLinearMap.snd ℝ ℝ ChartSpace) p :=
    hasFDerivAt_snd
  have h := hs.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have hr : HasFDerivAt (fun y : ChartPoint => R.speed * y.1)
      (R.speed • ContinuousLinearMap.fst ℝ ℝ ChartSpace) p :=
    hasFDerivAt_fst.const_smul R.speed
  have he := (h.const_sub R.radius).sub hr
  refine (DFunLike.congr_fun he.fderiv (0,v)).trans ?_
  simp only [sub_apply, neg_apply, smul_apply, two_smul, add_apply]
  change -(1 / (2 * ‖p.2‖) * (⟪p.2,v⟫ + ⟪p.2,v⟫)) - R.speed * 0 = _
  field_simp
  ring

theorem side_derivative_ne (R : Region) {p : ChartPoint} (hp : p.2 ≠ 0) :
    fderiv ℝ R.sideFunction p ≠ 0 := by
  intro he
  have hv := R.side_derivative hp p.2
  rw [he,zero_apply,real_inner_self_eq_norm_sq] at hv
  exact (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)))
    (norm_ne_zero_iff.mpr hp)) hv.symm

end Region

namespace Restrictions

variable {R : Region} (c : Restrictions R) {p : ChartPoint}

theorem top_derivative (p v : ChartPoint) : fderiv ℝ (c.extended c.top) p v = -v.1 := by
  have h : HasFDerivAt (fun q : ChartPoint => c.ell - q.1)
      (-ContinuousLinearMap.fst ℝ ℝ ChartSpace) p := hasFDerivAt_fst.const_sub c.ell
  exact DFunLike.congr_fun h.fderiv v

theorem light_derivative (o : c.Opt) (hp : p ∈ c.U) :
    fderiv ℝ (c.extended (c.light o)) p = fderiv ℝ o.val.1.extension p := by
  have hd := (o.val.1.extension_smooth.contDiffAt
    (R.openW.mem_nhds (c.U_W hp))).differentiableAt (by simp)
  exact (hd.hasFDerivAt.sub_const o.val.2).fderiv

theorem light_spatial (o : c.Opt) (hp : p ∈ c.U) :
    ∃ v : ChartSpace, fderiv ℝ (c.extended (c.light o)) p (0,v) ≠ 0 := by
  by_contra! h
  apply (mem_iInter.mp hp.2 o).2
  apply ContinuousLinearMap.ext
  intro v
  simp_rw [c.light_derivative o hp] at h
  exact h v

theorem regular (i : c.Index) (hp : p ∈ c.U) (h : c.extended i p = 0) :
    fderiv ℝ (c.extended i) p ≠ 0 := by
  revert h
  refine c.cases (P := fun i => c.extended i p = 0 → fderiv ℝ (c.extended i) p ≠ 0)
    ?_ ?_ ?_ (fun o => ?_) (fun s => ?_) i
  · intro _ he
    have H := R.graph_hasFDerivAt (p := p) hp.1.1.2
    have hh : fderiv ℝ (c.extended c.graph) p (1,0) = 1 := by
      exact (DFunLike.congr_fun H.fderiv (1,0)).trans (by simp)
    rw [he,zero_apply] at hh
    exact zero_ne_one hh
  · intro _ he
    have H := c.top_derivative p (1,0)
    rw [he,zero_apply] at H
    exact (neg_ne_zero.mpr one_ne_zero) H.symm
  · exact fun hz => R.side_derivative_ne (c.side_nonzero hp hz.le)
  · intro _ he
    obtain ⟨v,hv⟩ := c.light_spatial o hp
    exact hv (DFunLike.congr_fun he _)
  · intro _ he
    have h : HasFDerivAt (fun q : ChartPoint => q.1 - s.val)
        (ContinuousLinearMap.fst ℝ ℝ ChartSpace) p := hasFDerivAt_fst.sub_const s.val
    have hh : fderiv ℝ (c.extended (c.bottom s)) p (1,0) = 1 :=
      DFunLike.congr_fun h.fderiv (1,0)
    rw [he,zero_apply] at hh
    exact zero_ne_one hh

def data : Cuts.Data c.Index where
  U := c.U
  S := c.selected
  f := c.extended
  W := c.W
  openU := c.openU
  continuous := c.continuous_extended
  openW := c.openW
  sub := c.W_sub
  nonpos := fun i _ => c.W_nonpos i
  smooth := c.smooth_extended
  regular := fun i _ => c.regular i
  compact := c.cut_eq.symm ▸ c.compact

end Restrictions
end Curvature.Bel
