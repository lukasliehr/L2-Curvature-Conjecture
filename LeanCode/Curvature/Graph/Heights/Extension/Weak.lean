import Curvature.Graph.Heights.Basic
import Curvature.Graph.SmoothMap.Labels

/-!
# Restriction in the norm of the weak derivatives

Step 1 of `st:fd030-3:heights`. The chosen Hessian is taken
on the entire working chart. On the smaller ball it is still an
ordered weak Hessian and represents a symmetric bilinear form a.e.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Weighted (LocalSobolev Region vol)
open Labels (Index label working read)
open SmoothMap (rep rep_ae rep_smooth read_contDiff)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    {S : Selection p E} {i : Index S} (P : Ball S i)
    {Λ δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open Weighted (derivative JetIndex)
open Extension.Ball.Density (CartesianData eLpNorm_gradient_le_sum)

def sizeCost (hd : δ ∈ Ico (-1/2:ℝ) 0) :=
  (Labels.coordinate_restriction D.core hd (Labels.label_atlas S i) P.compact P.closed_target).choose

theorem sizeCost_finite :
    P.sizeCost D hd < ⊤ :=
  (Labels.coordinate_restriction D.core hd (Labels.label_atlas S i) P.compact P.closed_target).choose_spec.1

theorem data (u : D.core.XSpace δ) :
    let w := read S i (rep D hd d u)
    CartesianData P.O 2 4 w (fun α => derivative P.O α w) ∧
      weakSize P.O 4 w P.O ≤ P.sizeCost D hd * ‖u‖ₑ :=
  (Labels.coordinate_restriction D.core hd (Labels.label_atlas S i)
    P.compact P.closed_target).choose_spec.2 P.subset hg u _ (rep_ae D hd d u)

theorem local_four (u : D.core.XSpace δ) :
    LocalW2 P.O 4 (read S i (rep D hd d u)) := by
  intro α hα
  obtain ⟨hw,hm⟩ := (P.data D hd d u).1 α hα
  exact ⟨_,fun _ hs _ => hm.mono_measure (Measure.restrict_mono_set _ hs),hw⟩

theorem agreed (u : D.core.XSpace δ) :
    let w := read S i (rep D hd d u)
    Graph.second P.O w =ᵐ[P.μ] Graph.second (working S i) w := by
  have hu := SmoothMap.chart_local S D hd d i u
  have he (j k) := hu.derivative_restrict (show P.O ≤ working S i from P.subset_working)
    (α := Mixed.unitIndex j + Mixed.unitIndex k) (by simp)
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (he j)] with x hx
  exact axis_ext fun j => axis_ext fun k => by rw [second_axis,second_axis,hx]

theorem classical (u : D.core.XSpace δ) :
    ContDiffOn ℝ 1 (read S i (rep D hd d u)) P.O :=
  (read_contDiff S D hd d i u).mono P.subset_target

theorem weak_two (u : D.core.XSpace δ) :
    let w := read S i (rep D hd d u)
    WeakTwo P.O 4 w (fderiv ℝ w) (Graph.second (working S i) w) := by
  have hw := (P.local_four D hd d u).weakTwo
  have he := P.agreed D hd d u
  have he' (j k : Fin 3) : (fun x => Graph.second P.O (read S i (rep D hd d u)) x
      (Sobolev.axis j) (Sobolev.axis k)) =ᵐ[P.μ] fun x =>
        Graph.second (working S i) (read S i (rep D hd d u)) x (Sobolev.axis j) (Sobolev.axis k) :=
    he.mono fun _ h => by dsimp only; rw [h]
  refine ⟨WeakOne.classical (P.classical D hd d u),fun j k K hK hk =>
    (hw.second j k K hK hk).ae_eq
      ((he' j k).filter_mono (ae_mono (Measure.restrict_mono_set _ hK))),fun j k =>
      (hw.hessian j k).congr EventuallyEq.rfl (he' j k)⟩

theorem Hessian_bound (u : D.core.XSpace δ) :
    eLpNorm (Graph.second (working S i) (read S i (rep D hd d u))) 4 P.μ ≤
      9 * (P.sizeCost D hd * ‖u‖ₑ) := by
  have hu := (SmoothMap.chart_local S D hd d i u).restrict
    (show P.O ≤ working S i from P.subset_working)
  rw [← eLpNorm_congr_ae (P.agreed D hd d u)]
  have he (Ω : Region) (w : X → ℝ) :
      eLpNorm (Graph.second Ω w) 4 (vol Ω) ≤ eLpNorm (Weighted.hessian Ω w) 4 (vol Ω) := by
    have hb (x : X) : ‖Graph.second Ω w x‖ ≤ ‖Weighted.hessian Ω w x‖ := by
      rw [SmoothMap.second_eq]
      exact SmoothMap.bilinear_le _
    exact eLpNorm_mono (f := Graph.second Ω w) (g := Weighted.hessian Ω w) hb
  exact (he _ _).trans ((Labels.Compact.hessian_four hu).trans
    (mul_le_mul_right (P.data D hd d u).2 _))

theorem Hessian_mem (u : D.core.XSpace δ) :
    MemLp (Graph.second (working S i) (read S i (rep D hd d u))) 4 P.μ := by
  let w := read S i (rep D hd d u)
  have hh : Graph.second P.O w = SmoothMap.bilinear ∘ Weighted.hessian P.O w :=
    funext (SmoothMap.second_eq P.O w)
  have hu := (SmoothMap.chart_local S D hd d i u).restrict
    (show P.O ≤ working S i from P.subset_working)
  refine ⟨?_,(P.Hessian_bound D hd d u).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (P.sizeCost_finite D hd) enorm_lt_top))⟩
  apply AEStronglyMeasurable.congr _ (P.agreed D hd d u)
  change AEStronglyMeasurable (Graph.second P.O w) P.μ
  rw [hh]
  exact SmoothMap.bilinear.continuous.comp_aestronglyMeasurable hu.hessian_local.aestronglyMeasurable

theorem restriction :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : D.core.XSpace δ,
      let w := read S i (rep D hd d u)
      P.Wsize w (fderiv ℝ w) (Graph.second (working S i) w) ≤ C * ‖u‖ₑ := by
  refine ⟨13 * P.sizeCost D hd,ENNReal.mul_lt_top (by norm_num) (P.sizeCost_finite _ _),fun u => ?_⟩
  let w := read S i (rep D hd d u)
  let N := P.sizeCost D hd * ‖u‖ₑ
  have ht (a : JetIndex 2) : eLpNorm (derivative P.O a.val w) 4 P.μ ≤ N :=
    (Finset.single_le_sum (f := fun b : JetIndex 2 => eLpNorm (derivative P.O b.val w) 4 P.μ)
      (fun _ _ => zero_le) (Finset.mem_univ a)).trans (P.data D hd d u).2
  have hv : eLpNorm w 4 P.μ ≤ N := by
    simpa only [Weighted.zeroIndex_val,Weighted.derivative_zero] using ht (Weighted.zeroIndex 2)
  have hu := (SmoothMap.chart_local S D hd d i u).restrict
    (show P.O ≤ working S i from P.subset_working)
  have hd' : eLpNorm (fderiv ℝ w) 4 P.μ ≤ 3 * N := by
    have he := (P.local_four D hd d u).weakTwo.toWeakOne.unique
      (WeakOne.classical (P.classical D hd d u))
    rw [← eLpNorm_congr_ae he]
    have hn : eLpNorm (Graph.first P.O w) 4 P.μ =
        eLpNorm (Weighted.gradient P.O w) 4 P.μ :=
      eLpNorm_congr_norm_ae (.of_forall (Weighted.Elliptic.first_norm P.O w))
    rw [hn]
    refine (eLpNorm_gradient_le_sum (by norm_num : (1:ℝ≥0∞) ≤ 4)
      (fun j => (hu.partial_local (α := Mixed.unitIndex j) (by simp)).aestronglyMeasurable)).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      ht ⟨Mixed.unitIndex j,Weighted.mem_indices.mpr (by simp)⟩)).trans_eq (by simp [nsmul_eq_mul])
  refine (add_le_add (add_le_add hv hd') (P.Hessian_bound D hd d u)).trans_eq ?_
  unfold N
  ring

end Curvature.Graph.Heights.Ball
