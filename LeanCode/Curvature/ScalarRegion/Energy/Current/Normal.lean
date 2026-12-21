import Curvature.ScalarRegion.Energy.Current.Coordinates
import Curvature.Bel.LapseDeformation.Region

/-!
# The clock multiplier on a maximal scalar cut

For `st:fm187-1:cut-energy` apply the lapse identity on the original
two-sided spatial tube. Neither normal coordinates nor vanishing
shift are needed.
-/

open Filter Module Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel Chart

namespace CutData

variable (R : CutData) {p : ChartPoint}

theorem acceleration (hp : p ∈ R.O) (X Z : ChartPoint) (hz : Z.1 = 0) :
    R.g p (R.covariant R.T p X) (R.T p) = 0 ∧
    R.g p (R.covariant R.T p (R.T p)) Z = fderivWithin ℝ (Real.log ∘ R.n) R.O p Z := by
  obtain ⟨U,G,hu,hg,he⟩ := R.metric p hp
  obtain ⟨m,hm,hm'⟩ := R.smoothn.extend_side R.open_tube R.closed_allowed
  obtain ⟨Y,hY,hY'⟩ := R.smoothT.extend_side R.open_tube R.closed_allowed
  have hn := (hm.contDiffAt (R.open_tube.mem_nhds hp.1)).differentiableAt (by simp)
  have hy := (hY.contDiffAt (R.open_tube.mem_nhds hp.1)).differentiableAt (by simp)
  have hn' : 0 < m p := (hm' hp).symm ▸ R.lapse p hp
  let t := ContinuousLinearMap.fst ℝ ℝ ChartSpace
  have hf : ∀ᶠ q in 𝓝[R.O] p, G q (Y q) (Y q) = -1 ∧
      ∀ v, G q (Y q) v = -m q * fderiv ℝ t q v := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hg.isOpen.mem_nhds hu)]
      with q hq hqu
    rw [he ⟨hq,hqu⟩,hY' hq,hm' hq,t.hasFDerivAt.fderiv]
    exact ⟨R.unit q hq,R.normal q hq⟩
  have hz' : fderiv ℝ t p Z = 0 := by rw [t.hasFDerivAt.fderiv]; exact hz
  have h := LapseDeformation.chart (R.unique p hp) hp hg hu hy hn t.contDiff.contDiffAt hn'
    (hf.mono fun _ h => h.1) (hf.mono fun _ h => h.2) X Z hz'
  have hl : fderivWithin ℝ (Real.log ∘ R.n) R.O p = (m p)⁻¹ • fderiv ℝ m p := by
    have hh := (Real.hasDerivAt_log hn'.ne').comp_hasFDerivAt p hn.hasFDerivAt
    have heq : EqOn (Real.log ∘ R.n) (Real.log ∘ m) R.O :=
      fun q hq => congrArg Real.log (hm' hq).symm
    rw [fderivWithin_congr heq (heq hp),fderivWithin_eq_fderiv (R.unique p hp) hh.differentiableAt,
      hh.fderiv]
  have hy' : fderivWithin ℝ R.T R.O p = fderiv ℝ Y p :=
    ChartSmooth.derivative_eq R.unique R.open_tube hY (fun _ hx => hY' hx.1) hp hp.1
  simp only [covariant_apply,Region.D,hy',R.connection_eq hp hu hg he,hl,smul_apply,smul_eq_mul]
  rw [← hY' hp,← he ⟨hp,hu⟩]
  exact h

end CutData

namespace Frame

variable {R : CutData} (F : Frame R) {p : ChartPoint}

include F in
theorem div_normal (hp : p ∈ R.O) : R.div R.T p = 0 := by
  rw [F.div_frame hp,(R.acceleration hp (R.T p) 0 rfl).1,neg_zero,zero_add]
  exact F.maximal p hp

theorem k_trace (hp : p ∈ R.O) : ∑ i : Spatial, F.k p i i = 0 := by
  rw [show (fun i => F.k p i i) = (fun i : Spatial =>
    -R.g p (Region.D R.O R.g R.T p (F.e p i.succ)) (F.e p i.succ)) from rfl,
    Finset.sum_neg_distrib,F.maximal p hp,neg_zero]

theorem acceleration_entry (hp : p ∈ R.O) (i : Spatial) :
    R.g p (R.covariant R.T p (R.T p)) (F.e p i.succ) = F.a p i :=
  (R.acceleration hp (R.T p) (F.e p i.succ) (F.spatial_time hp i)).2

theorem normal_action (hp : p ∈ R.O) (X : ChartPoint) (j : Spatial) :
    R.g p (R.covariant R.T p X) (F.e p j.succ) =
      -R.g p X (R.T p) * F.a p j -
      ∑ i : Spatial, F.k p i j * R.g p X (F.e p i.succ) := by
  conv_lhs => rw [← F.expand hp X]
  simp only [map_add,map_sum,map_smul,add_apply,sum_apply,smul_apply,smul_eq_mul,
    F.acceleration_entry hp]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [k,CutData.covariant_apply]
  ring

theorem normal_work (hp : p ∈ R.O) (A : row) :
    -A (R.covariant R.T p ((R.g p).inverse A)) =
      (∑ j : Spatial, (∑ i : Spatial, F.k p i j * A (F.e p i.succ)) * A (F.e p j.succ)) +
        ∑ i : Spatial, F.a p i * (A (F.e p i.succ) * A (R.T p)) := by
  rw [F.eval hp A,(R.acceleration hp _ 0 rfl).1,neg_zero,zero_mul,zero_add,
    ← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [F.normal_action hp,(R.invertible hp).self_apply_inverse]
  ring

end Frame
end Curvature.ScalarRegion
