import Curvature.Graph.Labels.Gradient

/-!
# The end piece at the shifted weight

On the entire enlarged end the auxiliary cutoff equals one.
Hence the weak Hessian in labels is a restriction of the global
Hessian of this one partition piece. The order-two weight is
exactly 1/2 − δ.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Labels
open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted (LocalSobolev hessian vol)
open Weighted.Elliptic (JacobiData CoreAtlas target second_weight)
open Sobolev (classicalGradient)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {v : Y → ℝ} {Λ δ : ℝ} {c : OpenPartialHomeomorph Y X}

theorem restrict_hessian {U V : Weighted.Region} {f g : X → ℝ}
    (hu : LocalSobolev U 2 f) (hV : V ≤ U) (he : g =ᵐ[vol V] f) :
    hessian V g =ᵐ[vol V] hessian U f :=
  ((hu.restrict hV).congr he.symm).hessian_unique fun i j =>
    ((hu.weak_hessian i j).restrict hV).congr he.symm EventuallyEq.rfl

theorem hessian_mono (i : Index S) {f : X → ℝ} (hf : LocalSobolev (extended S i) 2 f)
    (β : ℝ) :
    (patch S i).size β 2 (hessian (working S i) f) ≤
      (larger S i).size β 2 (hessian (extended S i) f) := by
  have he := restrict_hessian hf (V := working S i) (working_sub S i) (g := f) EventuallyEq.rfl
  have hm := Measure.restrict_mono_set (volume : Measure X) (working_sub S i)
  apply add_le_add
  · refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure
      ((larger S i).weighted β (hessian (extended S i) f)) hm)
    filter_upwards [he] with x hx
    exact congrArg (weight S i x ^ β • ·) hx
  · exact (eLpNorm_congr_ae he).le.trans (eLpNorm_mono_measure _ hm)

variable [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (D : JacobiData Y) (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)

include he hr in
theorem end_piece (v : Y → ℝ) :
    EqOn (read S none v) (D.core.scalarPiece v (.inl D.index)) (extended S none) := by
  intro x hx
  have ht : x ∈ D.endChart.target := he.symm ▸ extended_target S none hx
  have hζ : D.core.ζ (.inl D.index) (D.endChart.symm x) = 1 := by
    refine D.core.plateau D.index _ ⟨D.endChart.map_target ht,?_⟩
    change 2*D.core.R₀ < ‖D.endChart (D.endChart.symm x)‖
    rw [D.endChart.right_inv ht,hr]
    change 3*p.R'-1 < ‖x‖ at hx
    linarith [p.R_ge,p.end_ge]
  change v (E.Φ.symm x) = D.endChart.target.indicator
    (fun y => D.core.ζ (.inl D.index) (D.endChart.symm y) • v (D.endChart.symm y)) x
  rw [indicator_of_mem ht,hζ,one_smul,he]

include he hr in
theorem end_hessian_raw (hd : δ ∈ Ico (-1/2:ℝ) 0) (hu : D.core.MemX δ v) :
    (larger S none).size (1/2-δ) 2 (hessian (extended S none) (read S none v)) ≤
      (ENNReal.ofReal (√2) + 1) * D.core.xNorm δ v := by
  let q : D.core.Index := .inl D.index
  let f := D.core.scalarPiece v q
  have hm := D.core.piece_weighted hd.1 hu.1 q
  have hw : Weighted.weightedNorm ⊤ 2 δ f ≤ D.core.scalarNorm 2 δ v := by
    apply Weighted.le_of_sq_eNorm
    rw [Weighted.weightedNorm_sq]
    exact D.core.piece_le v δ q
  have hh := restrict_hessian hm.1 (V := extended S none) le_top (g := read S none v)
    ((ae_restrict_mem (extended S none).isOpen.measurableSet).mono fun _ hx =>
      end_piece S D he hr v hx)
  rw [add_mul,one_mul]
  apply add_le_add
  · have heq : (larger S none).weighted (1/2-δ) (hessian (extended S none) (read S none v))
        =ᵐ[vol (extended S none)] Weighted.powWeight (1/2-δ) (hessian ⊤ f) :=
      hh.mono fun x hx => congrArg (Weighted.weight x ^ (1/2-δ) • ·) hx
    exact (eLpNorm_congr_ae heq).le.trans
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((second_weight hm).trans (mul_le_mul_right (hw.trans le_self_add) _)))
  · exact (eLpNorm_congr_ae hh).le.trans
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((Finset.single_le_sum (f := fun i => eLpNorm (hessian ⊤ (D.core.scalarPiece v i)) 4 volume)
          (fun _ _ => zero_le) (Finset.mem_univ q)).trans le_add_self))

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 800000
variable [MeasurableSpace Y] [BorelSpace Y]
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (u : D.core.XSpace δ)

include he hr hd in
theorem end_hessian (hg : IsRiemannian I g) (v : Y → ℝ)
    (ha : v =ᵐ[volumeMeasure hg] D.core.reprX u) :
    (larger S none).size (1/2-δ) 2 (hessian (extended S none) (read S none v)) ≤
      (ENNReal.ofReal (√2) + 1) * ‖u‖ₑ := by
  rw [D.core.xNorm_eq_of_ae hg u ha.symm]
  exact end_hessian_raw S D he hr hd ((D.core.exists_reprX hg).mpr ⟨u,ha.symm⟩)

include he hr hd d hc in
theorem end_decay (hv : ContMDiff I 𝓘(ℝ,ℝ) 1 v)
    (ha : v =ᵐ[volumeMeasure hg] D.core.reprX u) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 3*p.R'-1 ≤ R ∧
      ∀ x : X, R < ‖x‖ → ‖classicalGradient (read S none v) x‖ < ε := by
  have hs : ContDiffOn ℝ 1 (read S none v) (extended S none) :=
    (chart_smooth hv E.end_atlas).mono (extended_target S none)
  have hl : LocalSobolev (extended S none) 2 (read S none v) :=
    (((D.core.exists_reprX hg).mpr ⟨u,ha.symm⟩).1.1 E.Φ E.end_atlas).restrict (extended_target S none)
  refine gradient_decay hs hl ?_ ?_
  · refine ⟨(classical_continuous hs).aestronglyMeasurable
      (extended S none).isOpen.measurableSet,?_⟩
    have hh := gradient_lp S D hd d hc u hv ha none 4 (by simp)
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (extended_target S none))).trans_lt
      (hh.trans_lt (ENNReal.mul_lt_top (gradCost_finite D hd Λ 4) enorm_lt_top))
  · refine ⟨hl.hessian_local.aestronglyMeasurable,?_⟩
    exact (le_add_self.trans (end_hessian S D he hr hd u hg v ha)).trans_lt
      (ENNReal.mul_lt_top (by finiteness) enorm_lt_top)

end Curvature.Graph.Labels
