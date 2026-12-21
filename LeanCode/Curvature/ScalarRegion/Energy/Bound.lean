import Curvature.ScalarRegion.Energy.Quantities
import Curvature.ScalarRegion.Energy.Current.Value

/-!
# A common bound before estimating the bulk

Lemma 124.7 (`st:fm187-1:cut-energy`). Each fixed terminal time,
including the initial time, uses the cut without a phase. For a full
optical face take the last slice and retain only the optical output.
This proves finiteness before any absorption at the supremum.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel Energy

namespace Optical

variable {R : CutData} (o : Optical R R.last)

def cut : Cut R := ⟨R.last,right_mem_Icc.mpr R.width.le,some o⟩

theorem on_cut {p : ChartPoint} (hp : p ∈ R.Ω) : p ∈ (R.optics o.W o.openW o.sub).O :=
  o.mem ⟨hp,hp.1.2.2⟩

theorem whole : o.cut.D ∩ o.level = R.Ω ∩ o.level := by
  ext p
  refine ⟨fun h => ⟨o.cut.subset h.1,h.2⟩,fun h => ⟨⟨⟨h.1,h.1.1.2.2⟩,?_⟩,h.2⟩⟩
  intro i
  rw [Subsingleton.elim i (⟨o,rfl⟩ : o.cut.Opt)]
  exact h.2.2.ge

theorem compact : IsCompact (R.Ω ∩ o.level) :=
  o.phase.compact_level o.v R.compact (fun _ hp => o.on_cut hp)

end Optical

namespace Field

variable {R : CutData} {K : Type*} [Fintype K] (Z : Field R K) (k : Kind)

def bulk (k : Kind) := ∫ p in R.Ω, |R.div (R.current (Z.P k)) p| ∂R.dV

def bound (k : Kind) := R.tilt * Z.I.toReal ^ 2 + Z.bulk k

theorem bulk_nonneg : 0 ≤ Z.bulk k := integral_nonneg fun _ => abs_nonneg _

theorem bound_nonneg : 0 ≤ Z.bound k :=
  add_nonneg (mul_nonneg (tilt_pos R).le (sq_nonneg _)) (Z.bulk_nonneg k)

theorem cut_bound (c : Cut R) :
    c.topFlux (Z.P k) + ∑ o, c.lightFlux (Z.P k) o ≤ Z.bound k := by
  have hi := R.bulk_integrable (Z.good k)
  have hc := hi.mono_set c.subset
  refine (closed_scalar_cuts c Z k).2.trans (add_le_add_right ?_ _)
  exact (integral_mono hc hc.abs (fun _ => le_abs_self _)).trans
    (setIntegral_mono_set hi.abs (.of_forall fun _ => abs_nonneg _) c.subset.eventuallyLE)

theorem time_bound (s : R.J) :
    (∫ x, Z.P k (s.val,x) (R.T (s.val,x)) ∂R.sliceMeasure s.val) ≤ Z.bound k := by
  let c := Cut.time R s
  have hh := Z.cut_bound k c
  rw [Restrictions.absent_sum (o := c.opt) rfl,add_zero] at hh
  rw [CutData.sliceMeasure,R.pieces_time]
  exact hh

theorem optical_bound (o : Optical R R.last) :
    (∫ p in R.Ω ∩ o.level, Z.P k p (o.phase.L p) ∂o.measure) ≤ Z.bound k := by
  have hh := Z.cut_bound k o.cut
  have hn : 0 ≤ o.cut.topFlux (Z.P k) :=
    setIntegral_nonneg o.cut.top_compact.measurableSet fun x hx =>
      (Z.good k).pos _ (Or.inl (o.cut.subset hx)) _ (R.future (o.cut.subset_O hx))
  rw [Restrictions.present_sum (o := o.cut.opt) (x := o) rfl] at hh
  rw [← o.whole]
  exact (le_add_of_nonneg_left hn).trans hh

theorem value_bound : Z.V < ⊤ ∧ Z.V.toReal ^ 2 ≤ Z.bound .value := by
  refine to_sq (Z.bound_nonneg .value) (iSup_le (fun s => ?_))
  obtain ⟨ht,he⟩ := Z.square_values.slice s.val
  refine of_sq ht (he.trans_le ?_)
  refine le_trans (le_of_eq ?_) (Z.time_bound .value s)
  apply integral_congr_ae
  filter_upwards [R.ae_slice s.val] with x hx
  exact (Z.top_value hx.1).symm

end Field

namespace Frame

variable {R : CutData} (F : Frame R) {K : Type*} [Fintype K] (Z : Field R K)
    {ι : Type*} (H : ι → Optical R R.last)

theorem top_bound : F.E Z < ⊤ ∧ (F.E Z).toReal ^ 2 ≤ 2 * Z.bound .energy := by
  refine to_sq (mul_nonneg (by norm_num) (Z.bound_nonneg .energy)) (iSup_le (fun s => ?_))
  obtain ⟨ht,he⟩ := (F.square_partial Z).slice s.val
  exact of_sq ht ((he.trans (F.slice_formula Z s.val)).trans_le
    (mul_le_mul_of_nonneg_left (Z.time_bound .energy s) (by norm_num)))

theorem optical_formula (o : Optical R R.last) :
    F.opticalSize Z o < ⊤ ∧ (F.opticalSize Z o).toReal ^ 2 =
      2 * ∫ p in R.Ω ∩ o.level, Z.P .energy p (o.phase.L p) ∂o.measure := by
  let μ := o.measure.restrict (R.Ω ∩ o.level)
  have he : F.faceSq Z o =ᵐ[μ] fun p => 2 * Z.P .energy p (o.phase.L p) :=
    (ae_restrict_mem o.compact.measurableSet).mono fun _ hp =>
      (F.null_energy Z hp.1.1 (o.phase.null _ hp.2.1) (o.phase.pair hp.2.1)).symm
  have hi : Integrable (fun p => Z.P .energy p (o.phase.L p)) μ := by
    unfold μ
    rw [← o.whole]
    exact o.cut.light_integrable (Z.good .energy) ⟨o,rfl⟩
  have hm : Integrable (F.faceSq Z o) μ := (hi.const_mul 2).congr he.symm
  have hn : ∀ᵐ p ∂μ, 0 ≤ F.faceSq Z o p := .of_forall fun _ => by unfold faceSq; positivity
  obtain ⟨h₁,h₂⟩ := root_eq hm hn
  exact ⟨h₁,h₂.trans ((integral_congr_ae he).trans (integral_const_mul _ _))⟩

theorem flux_bound :
    F.flux Z H < ⊤ ∧ (F.flux Z H).toReal ^ 2 ≤ 2 * Z.bound .energy := by
  refine to_sq (mul_nonneg (by norm_num) (Z.bound_nonneg .energy)) (iSup_le (fun i => ?_))
  obtain ⟨ht,he⟩ := F.optical_formula Z (H i)
  exact of_sq ht (he.trans_le (mul_le_mul_of_nonneg_left
    (Z.optical_bound .energy (H i)) (by norm_num)))

end Frame
end Curvature.ScalarRegion
