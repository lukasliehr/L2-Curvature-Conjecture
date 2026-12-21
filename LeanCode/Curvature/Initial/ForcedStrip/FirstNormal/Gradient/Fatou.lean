import Curvature.Initial.ForcedStrip.LapseMultipliers.Bulk
import Curvature.Initial.ForcedStrip.Background.Integration
import Curvature.Initial.ForcedStrip.Measurable

/-!
# All-slice second norms from essential bounds

In `st:initial-angular:W-bounds`, the full-measure set of good
times need not contain the endpoints. Approach each time through
the good interior slices and apply Fatou to the actual area density.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label)
open Continuity (times box)
open Norms (timeMeasure timeSup leafLp mixedLp)

theorem good_times {P : ℝ → Prop} (hp : ∀ᵐ t ∂timeMeasure, P t) {s : ℝ} (hs : s ∈ times 2) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ times 2 ∧ P (t n)) ∧ Tendsto t atTop (𝓝 s) := by
  let S := {t | t ∈ times 2 → P t}
  have hd : Dense S := (volume : Measure ℝ).dense_of_ae (ae_imp_of_ae_restrict hp)
  have he : s ∈ closure (Ioo (-2:ℝ) 2 ∩ S) := by
    refine closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure ?_
    rwa [closure_Ioo (by norm_num : (-2:ℝ) ≠ 2)]
  obtain ⟨t,ht,hl⟩ := mem_closure_iff_seq_limit.mp he
  refine ⟨t,fun n => ?_,hl⟩
  have hn := Ioo_subset_Icc_self (ht n).1
  exact ⟨hn,(ht n).2 hn⟩

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {f : Ambient → ℝ}

include H

theorem timeSup_le (hf : ContinuousOn f (F.S w)) {A : ℝ≥0∞}
    (ha : ∀ᵐ s ∂timeMeasure, leafLp F g w s 2 f ≤ A) :
    timeSup (fun s => leafLp F g w s 2 f) ≤ A := by
  let v := fun z : Label => F.rho g w z.1 z.2 * ‖f (F.X w z)‖ ^ 2
  let u := fun z => ENNReal.ofReal (v z)
  have hc : ContinuousOn u (box 2) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((Volume.rho_continuous H w).mul ((Measurable.continuous_pull hf).norm.pow 2))
  have he (r) (hr : r ∈ times 2) :
      leafLp F g w r 2 f ^ 2 = ∫⁻ y : Plane, u (r,y) := by
    have hh : Continuous (F.pullScalar w f r) :=
      Parabolic.Graph.slice_continuous (Measurable.continuous_pull hf) hr
    have hm := (Norms.density_smooth H.ambient F w hr).1.continuous.measurable.ennreal_ofReal
    have hsq : leafLp F g w r 2 f ^ 2 =
        ∫⁻ y, ‖F.pullScalar w f r y‖ₑ ^ 2 ∂F.chartArea g w r := by
      simpa [leafLp] using eLpNorm_nnreal_pow_eq_lintegral (f := F.pullScalar w f r)
        (μ := F.chartArea g w r) (p := 2) two_ne_zero
    refine hsq.trans ((lintegral_withDensity_eq_lintegral_mul _ hm
      (hh.measurable.enorm.pow_const 2)).trans (lintegral_congr fun y => ?_))
    have hr : 0 ≤ F.rho g w r y := (Volume.rho_pos H w (r,y) ⟨hr,trivial⟩).le
    simp only [u,v,ENNReal.ofReal_mul hr,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    rfl
  refine iSup₂_le fun s hs => ?_
  obtain ⟨t,ht,hl⟩ := good_times ha hs
  have hm (n) : _root_.Measurable (fun y => u (t n,y)) :=
    (Parabolic.Graph.slice_continuous hc (ht n).1).measurable
  have hu (y : Plane) : Tendsto (fun n => u (t n,y)) atTop (𝓝 (u (s,y))) := by
    refine (hc (s,y) ⟨hs,trivial⟩).tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.mpr ⟨hl.prodMk_nhds tendsto_const_nhds,
      .of_forall fun n => ⟨(ht n).1,trivial⟩⟩
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [he s hs]
  refine (Background.fatou_limit volume hm hu).trans (liminf_le_of_frequently_le'
    (Eventually.frequently (.of_forall fun n => ?_)))
  rw [← he _ (ht n).1]
  exact pow_le_pow_left₀ zero_le (ht n).2 2

theorem timeSup_le_mixed (hf : ContinuousOn f (F.S w)) :
    timeSup (fun s => leafLp F g w s 2 f) ≤ mixedLp F g w ⊤ 2 f := by
  refine timeSup_le H hf ?_
  simpa using LapseMultipliers.ae_leaf (F := F) (w := w) (g := g)
    (n := 2) (f := f) le_rfl

end Curvature.Initial.ForcedStrip.FirstNormal
