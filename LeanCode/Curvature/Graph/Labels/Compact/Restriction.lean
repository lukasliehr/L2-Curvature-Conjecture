import Curvature.Graph.Labels.Compact.Overlap
import Curvature.Graph.Labels.Basic

/-!
# Restriction in the sum norm of the multi-indices

The `W²⁴` estimate in `st:fd030-3:labels` on any relatively
compact coordinate ball uses only the core atlas, weight, chart
and compact set. It holds for every representative, so it
descends to the actual classes of the domain space.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Labels

open Weighted (LocalSobolev derivative hessian degree JetIndex Region vol)
open Weighted.Elliptic (CoreAtlas LocalScalar target transition)
open Sobolev (axis)

open Extension.Ball.Density (CartesianData)

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    {δ : ℝ} (A : CoreAtlas Y) {c : OpenPartialHomeomorph Y X} {K : Set X}
variable [MeasurableSpace Y] [BorelSpace Y] {g : BilinearField I Y}

set_option synthInstance.maxHeartbeats 80000

theorem local_in_chart (hg : IsRiemannian I g) (u : A.XSpace δ) {v : Y → ℝ}
    (he : v =ᵐ[Harmonic.volumeMeasure hg] A.reprX u) (hc : c ∈ maximalAtlas I ∞ Y)
    {U : Region} (hU : (U : Set X) ⊆ c.target) :
    LocalSobolev U 2 (v ∘ c.symm) :=
  (((A.memX_repr u).1.1.congr he.symm) c hc).restrict hU

theorem coordinate_restriction (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (hc : c ∈ maximalAtlas I ∞ Y) (hk : IsCompact K) (hs : K ⊆ c.target) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {U : Region}, (U : Set X) ⊆ K →
      ∀ {g : BilinearField I Y} (hg : IsRiemannian I g) (u : A.XSpace δ) (v : Y → ℝ),
        v =ᵐ[Harmonic.volumeMeasure hg] A.reprX u →
        CartesianData U 2 4 (v ∘ c.symm) (fun α => derivative U α (v ∘ c.symm)) ∧
        weakSize U 4 (v ∘ c.symm) U ≤ C * ‖u‖ₑ := by
  obtain ⟨C,hC,h⟩ := Compact.compact_derivative A hd hc hk hs
  refine ⟨∑ _ : JetIndex 2, C,ENNReal.sum_lt_top.mpr (fun _ _ => hC),
    fun {U} hU {g} hg u v he => ?_⟩
  have hv := (A.exists_reprX hg).mpr ⟨u,he.symm⟩
  have hl := hv.1.1 c hc
  have hu : U ≤ target c := hU.trans hs
  have hh (α : JetIndex 2) :
      eLpNorm (derivative U α.val (v ∘ c.symm)) 4 (vol U) ≤ C * ‖u‖ₑ := by
    rw [eLpNorm_congr_ae (hl.derivative_restrict hu (Weighted.mem_indices.mp α.property)),
      A.xNorm_eq_of_ae hg u he.symm]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hU)).trans (h hv α)
  constructor
  · intro α hα
    exact ⟨(hl.restrict hu).weak ⟨α,hα⟩,
      ((hl.restrict hu).derivative_local ⟨α,hα⟩).aestronglyMeasurable,
      (hh ⟨α,hα⟩).trans_lt (ENNReal.mul_lt_top hC enorm_lt_top)⟩
  · rw [weakSize,Finset.sum_mul]
    exact Finset.sum_le_sum fun α _ => hh α

theorem compact_ball_restriction (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (hc : c ∈ maximalAtlas I ∞ Y) {x : X} {r : ℝ} (hs : closedBall x r ⊆ c.target) :
    let U : Region := ⟨ball x r,isOpen_ball⟩
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {g : BilinearField I Y} (hg : IsRiemannian I g) (u : A.XSpace δ) (v : Y → ℝ),
        v =ᵐ[Harmonic.volumeMeasure hg] A.reprX u →
        CartesianData U 2 4 (v ∘ c.symm) (fun α => derivative U α (v ∘ c.symm)) ∧
        weakSize U 4 (v ∘ c.symm) U ≤ C * ‖u‖ₑ := by
  obtain ⟨C,hC,h⟩ := coordinate_restriction A hd hc (isCompact_closedBall _ _) hs
  exact ⟨C,hC,h ball_subset_closedBall⟩

namespace Compact

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem hessian_four {U : Region} {f : X → ℝ} (hf : LocalSobolev U 2 f) :
    eLpNorm (hessian U f) 4 (vol U) ≤ 9 * weakSize U 4 f U := by
  let a (q : Fin 3 × Fin 3) : JetIndex 2 :=
    ⟨Mixed.unitIndex q.1 + Mixed.unitIndex q.2,Weighted.mem_indices.mpr (by simp)⟩
  let F (q : Fin 3 × Fin 3) (x : X) := ‖derivative U (a q).val f x‖
  have he (x : X) : ‖hessian U f x‖ ≤ (∑ q, F q) x := by
    rw [Finset.sum_apply]
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun q => F q x) (fun _ _ => norm_nonneg _))
    rw [Weighted.hessian_sq,Fintype.sum_prod_type]
  have hm (q) (_ : q ∈ Finset.univ) : AEStronglyMeasurable (F q) (vol U) :=
    (hf.derivative_local (a q)).aestronglyMeasurable.norm
  refine (eLpNorm_mono_real he).trans ((eLpNorm_sum_le hm
    (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans ?_)
  calc
    _ ≤ ∑ _ : Fin 3 × Fin 3, weakSize U 4 f U := by
      refine Finset.sum_le_sum fun q _ => ?_
      unfold F
      rw [eLpNorm_norm]
      exact Finset.single_le_sum (f := fun α : JetIndex 2 =>
        eLpNorm (derivative U α.val f) 4 (vol U)) (fun _ _ => zero_le) (Finset.mem_univ (a q))
    _ = _ := by simp [nsmul_eq_mul]

end Compact
end Curvature.Graph.Labels
