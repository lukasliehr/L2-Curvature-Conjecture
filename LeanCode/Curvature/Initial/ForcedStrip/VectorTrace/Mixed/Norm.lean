import Curvature.Initial.ForcedStrip.Volume
import Curvature.Initial.ForcedStrip.VectorTrace.Basic
import Curvature.Initial.ForcedStrip.Measurable

/-!
# Mixed norms of continuous scalar lengths

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Measurability
uses the actual induced area density. The triangle inequality holds
also when some of the horizontal norms are infinite.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label)
open RicciCoordinates (form field)
open Continuity (frame times box length)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH)
open Low (symbolLength vectorSize)
open Sobolev (sum_coord_axis axis)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {c x : Ambient} {s : ℝ}

namespace Mixed

variable (H : Datum τ CL ε g k F) {u v : Ambient → ℝ}
include H

theorem leaf_measurable (hu : ContinuousOn u (F.S w)) {q : ℝ≥0∞}
    (hq : q ≠ 0) (hq' : q ≠ ⊤) :
    AEMeasurable (fun s => leafLp F g w s q u) timeMeasure := by
  have hi : Continuous (fun z : times 2 × Plane => ((z.1.val,z.2) : Label)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hr := (Volume.rho_continuous H w).comp_continuous hi (fun z => ⟨z.1.property,trivial⟩)
  have hc := (Measurable.continuous_pull hu).comp_continuous hi (fun z => ⟨z.1.property,trivial⟩)
  have he (s : times 2) : leafLp F g w s q u =
      (∫⁻ y, ENNReal.ofReal (F.rho g w s y) * ‖u (F.X w (s,y))‖ₑ ^ q.toReal) ^
        (1/q.toReal) := by
    have hm := (Measurable.continuous_pull hu).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨s.property,trivial⟩)
    have hd := (Norms.density_smooth H.ambient F w s.property).1.continuous.measurable.ennreal_ofReal
    rw [leafLp,eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq']
    exact congrArg (· ^ (1/q.toReal))
      (lintegral_withDensity_eq_lintegral_mul _ hd (hm.measurable.enorm.pow_const q.toReal))
  refine aemeasurable_restrict_of_measurable_subtype measurableSet_Icc ?_
  change _root_.Measurable (fun s : times 2 => leafLp F g w s q u)
  simp_rw [he]
  exact ((hr.measurable.ennreal_ofReal.mul (hc.measurable.enorm.pow_const q.toReal)).lintegral_prod_right').pow_const _

theorem mono (hu : ContinuousOn u (F.S w)) (hv : ContinuousOn v (F.S w))
    {a : ℝ} (h : ∀ x ∈ F.S w, ‖u x‖ ≤ a * ‖v x‖) :
    mixedLp F g w 2 4 u ≤ ENNReal.ofReal a * mixedLp F g w 2 4 v := by
  refine Norms.time_le 2 _ (leaf_measurable H hu (by norm_num) (by norm_num))
    (leaf_measurable H hv (by norm_num) (by norm_num)) ?_
  intro s hs
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (.of_forall fun y => h _ (F.mem w (z := (s,y)) ⟨hs,trivial⟩)) _

theorem add (hu : ContinuousOn u (F.S w)) (hv : ContinuousOn v (F.S w)) :
    mixedLp F g w 2 4 (u + v) ≤ mixedLp F g w 2 4 u + mixedLp F g w 2 4 v := by
  have hm {a : Ambient → ℝ} (ha : ContinuousOn a (F.S w)) :=
    leaf_measurable H ha (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num)
  simp only [mixedLp,timeLp,if_pos (hm hu),if_pos (hm hv),if_pos (hm (hu.add hv))]
  refine le_trans (eLpNorm_mono_enorm_ae ?_) (eLpNorm_add_le (hm hu).aestronglyMeasurable
    (hm hv).aestronglyMeasurable (by norm_num))
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  have hc {a : Ambient → ℝ} (ha : ContinuousOn a (F.S w)) : Continuous (F.pullScalar w a s) :=
    ha.comp_continuous (F.chart w hs).1.continuous (fun _ => F.mem w ⟨hs,trivial⟩)
  simp only [enorm_eq_self,Pi.add_apply]
  exact eLpNorm_add_le (hc hu).aestronglyMeasurable (hc hv).aestronglyMeasurable (by norm_num)

theorem sum {ι : Type*} [Fintype ι] {u : ι → Ambient → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (F.S w)) :
    mixedLp F g w 2 4 (∑ i, u i) ≤ ∑ i, mixedLp F g w 2 4 (u i) := by
  classical
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty =>
    have he (s : ℝ) : F.pullScalar w 0 s = 0 := rfl
    simp [mixedLp,leafLp,timeLp,he,aemeasurable_const]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hs : ContinuousOn (∑ j ∈ S, u j) (F.S w) := by
      simp only [show (∑ j ∈ S, u j) = fun x => ∑ j ∈ S, u j x from
        funext fun _ => Finset.sum_apply ..]
      exact continuousOn_finsetSum _ fun j _ => hu j
    exact (add H (hu i) hs).trans (add_le_add le_rfl ih)

end Mixed
end Curvature.Initial.ForcedStrip.VectorTrace
