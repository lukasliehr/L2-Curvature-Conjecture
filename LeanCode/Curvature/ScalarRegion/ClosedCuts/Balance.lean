import Curvature.ScalarRegion.ClosedCuts.Spacelike
import Curvature.Bel.Cuts.ClosedDivergence
import Curvature.Bel.Cuts.FaceDensity.Compare

/-!
# Signed balance for the optional scalar cut

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). The defining scalar
for the optical face is the same extension used by the disintegration
argument. Restrict its level measure to the actual compact face.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.Cut
open Bel

variable {R : CutData} (c : Cut R) {P : ChartPoint → row} (A : R.Extension P)

def lightFlux (P : ChartPoint → row) (o : c.Opt) :=
  ∫ p in c.D ∩ o.val.level, P p (o.val.phase.L p) ∂o.val.measure

theorem light_measure (o : c.Opt) :
    o.val.measure.restrict (c.data.face (c.light o)) =
      ((c.data.σ (c.light o)).restrict (c.data.face (c.light o))).withDensity
        (fun p => ENNReal.ofReal (R.density p / o.val.phase.b p)) := by
  let i := c.light o
  have he : (c.data.σ i).restrict c.U =
      (o.val.phase.ambient o.val.v).σ.restrict c.U :=
    (c.data.level i).sigma_eq_on_open (o.val.phase.ambient o.val.v) rfl c.U c.openU
      Subset.rfl (fun _ hx => mem_iInter.mp hx.2 o) (fun _ _ => rfl)
  have hs : c.data.face i ⊆ c.U := fun _ h => h.2.1
  have ho : c.data.face i ⊆ (R.optics o.val.W o.val.openW o.val.sub).O :=
    fun _ h => o.val.mem (c.face_D h).1
  have hσ : (c.data.σ i).restrict (c.data.face i) =
      (o.val.phase.ambient o.val.v).σ.restrict (c.data.face i) := by
    rw [← Measure.restrict_restrict_of_subset (μ := c.data.σ i) hs,he,
      Measure.restrict_restrict_of_subset hs]
  rw [Optical.measure,Phase.measure,restrict_withDensity (c.data.compact_face _).measurableSet,
    Measure.restrict_restrict_of_subset ho,← hσ]
  rfl

theorem light_trace (o : c.Opt) : c.output A (c.light o) = c.lightFlux P o := by
  let i := c.light o
  have hm := (c.data.compact_face i).measurableSet
  have hw : ContinuousOn (fun p => R.density p / o.val.phase.b p) (c.data.face i) :=
    o.val.phase.weight_continuous.mono (fun _ hp => o.val.mem (c.face_D hp).1)
  have h := (hw.aemeasurable (μ := c.data.σ i) hm).ennreal_ofReal
  rw [output,lightFlux,← c.face_light o,c.light_measure o,
    integral_withDensity_eq_integral_toReal_smul₀ h (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hm fun p hp => ?_
  have hd := c.face_D hp
  have ho := c.face_O hp
  have hs := o.val.mem hd.1
  have he : fderiv ℝ (c.f i) p (R.current P p) =
      (o.val.phase.b p)⁻¹ * R.g p (o.val.phase.L p) (R.current P p) :=
    (DFunLike.congr_fun (c.derivative_light o hd) _).trans
      (o.val.phase.differential _ hs _)
  rw [c.action A hp,he,R.symm ho,R.current_pair ho,
    ENNReal.toReal_ofReal (div_nonneg (R.density_pos ho).le (o.val.phase.positive p hs).le),
    smul_eq_mul,div_eq_mul_inv]
  ring

@[simp] theorem graph_input : c.graph ∉ c.selected := by simp [selected,graph,top,light]
@[simp] theorem top_selected : c.top ∈ c.selected := Or.inl rfl
@[simp] theorem side_input : c.side ∉ c.selected := by simp [selected,side,top,light]
@[simp] theorem light_selected (o : c.Opt) : c.light o ∈ c.selected := Or.inr ⟨o,rfl⟩

theorem sum_indices {G : Type*} [AddCommMonoid G] (F : c.Index → G) :
    ∑ i, F i = (F c.graph + F c.top + F c.side) + ∑ o, F (c.light o) := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_three]
  rfl

open scoped Classical in
theorem sum_selected (F : c.Index → ℝ) :
    ∑ i ∈ Finset.univ.filter (· ∈ c.selected), F i =
      F c.top + ∑ o, F (c.light o) := by
  rw [Finset.sum_filter,c.sum_indices]
  simp

open scoped Classical in
theorem sum_inputs (F : c.Index → ℝ) :
    ∑ i ∈ Finset.univ.filter (· ∉ c.selected), F i = F c.graph + F c.side := by
  rw [Finset.sum_filter,c.sum_indices]
  simp

open scoped Classical in
theorem balance (hP : R.Good P) :
    c.topFlux P + (∑ o, c.lightFlux P o) ≤ R.graphFlux P +
      ∫ p in c.D, R.div (R.current P) p ∂R.dV := by
  obtain ⟨V⟩ := R.extension (P := P) (fun _ h => hP.smooth _ (Or.inl h))
  have H := c.data.closed_divergence V.smooth.contDiffOn c.null_overlaps
  change (∑ i ∈ Finset.univ.filter (· ∈ c.selected), c.output V i) ≤
    (∫ p in c.data.D, Cuts.divergence V.V p) +
    ∑ i ∈ Finset.univ.filter (· ∉ c.selected), c.input V i at H
  rw [c.sum_selected,c.sum_inputs,c.data_D,V.bulk c.compact c.subset,c.top_trace V hP,
    c.side_trace V (fun _ h => hP.pos _ (Or.inl h)),add_zero,add_comm _ (c.input V c.graph)] at H
  simp_rw [c.light_trace V] at H
  exact H.trans (add_le_add_left (c.graph_trace V hP) _)

end Curvature.ScalarRegion.Cut
