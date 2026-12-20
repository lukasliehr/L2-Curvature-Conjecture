import Curvature.Elliptic.DifferenceQuotient.CommLinear

/-!
# Convergence on the dense class of smooth fields

Step 1 of `st:cz-b:difference-quotient`. In the difference of the
two derivatives, subtract the classical product rule. Each remaining
term is a local convolution error with a bounded coefficient.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient
open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}
    {q : Domain d → Coefficient d} {G : Domain d → Domain d}
    (ρ : Mollifier (Domain d)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)

private structure Vanishes (K : Set (Domain d)) (U : ℕ → Domain d → Domain d) : Prop where
  continuous : ∀ n, ContinuousOn (U n) K
  tends : Tendsto (fun n => eLpNorm (U n) 2 (volume.restrict K)) atTop (𝓝 0)

variable {U V : ℕ → Domain d → Domain d}

private theorem Vanishes.add (h : Vanishes K U) (v : Vanishes K V) (hk : IsCompact K) :
    Vanishes K (fun n => U n + V n) := by
  refine ⟨fun n => (h.continuous n).add (v.continuous n),?_⟩
  have he := h.tends.add v.tends
  rw [zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le) ?_
  exact fun n => eLpNorm_add_le ((h.continuous n).aestronglyMeasurable hk.measurableSet)
    ((v.continuous n).aestronglyMeasurable hk.measurableSet) (by norm_num)

private theorem Vanishes.neg (h : Vanishes K U) : Vanishes K (fun n => -U n) := by
  refine ⟨fun n => (h.continuous n).neg, h.tends.congr fun n => ?_⟩
  exact (eLpNorm_neg _ _ _).symm

private theorem Vanishes.act (h : Vanishes K U) (hk : IsCompact K) (hq : ContinuousOn q K) :
    Vanishes K (fun n => applyField q (U n)) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hq
  refine ⟨fun n => ((matrixAction d).continuous.comp_continuousOn hq).clm_apply (h.continuous n),?_⟩
  have he := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h.tends (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le) ?_
  intro n
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using
    (euclideanOperator (q x)).le_of_opNorm_le ((opNorm_le_frobenius _).trans (hC x hx)) _

private theorem Vanishes.on (h : Vanishes K U) (hk : IsCompact K) (he : ∀ n, EqOn (U n) (V n) K) :
    Vanishes K V := by
  refine ⟨fun n => (h.continuous n).congr (he n).symm,h.tends.congr fun n => ?_⟩
  exact eLpNorm_congr_ae ((ae_restrict_mem hk.measurableSet).mono fun _ hx => he n hx)

private theorem vanishes_error (hK : IsCompact K) (hA : IsCompact A) (hk : K ⊆ A)
    (hg : ContinuousOn G A) (ht : Tendsto ε atTop (𝓝 0)) :
    Vanishes K (fun n => regularize ρ hε A G n - G) := by
  have hm : MemLp G 2 (volume.restrict A) :=
    memLp_two_of_continuousOn hg (Subset.refl A) hA
  exact ⟨fun n => (regularize_smooth ρ hε hA hm n).continuous.continuousOn.sub (hg.mono hk),
    local_convergence ρ hε hA.measurableSet hK hk hm ht⟩

theorem coord_regularize (hs : A ⊆ Ω) (hg : ContDiffOn ℝ ∞ G Ω) (i : Fin d) (n : ℕ)
    (hx : closedBall x (ε n * ρ.radius) ⊆ interior A) :
    coord i (regularize ρ hε A G n) x = regularize ρ hε A (coord i G) n x := by
  let V : Opens (Domain d) := ⟨interior A,isOpen_interior⟩
  have hw : HasWeakDeriv volume V [axis i] (A.indicator G) (A.indicator (coord i G)) := by
    have hv : ContDiffOn ℝ 1 G V := (hg.mono (show (V : Set (Domain d)) ⊆ Ω from
      interior_subset.trans hs)).of_le (by simp)
    refine (hasWeakDeriv_of_contDiffOn hv (axis i)).congr ?_ ?_
    · filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
      exact (indicator_of_mem (interior_subset hy) G).symm
    · filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
      exact (indicator_of_mem (interior_subset hy) (coord i G)).symm
  exact ρ.weak_derivative (hε n) hx hw

private theorem commRow_vanishes (hK : IsCompact K) (hA : IsCompact A) (hk : K ⊆ A)
    (hs : A ⊆ Ω) (hq : ContDiffOn ℝ ∞ q Ω) (hg : ContDiff ℝ ∞ G) (ht : Tendsto ε atTop (𝓝 0))
    (hr : ∀ n, ∀ x ∈ K, closedBall x (ε n * ρ.radius) ⊆ interior A) (i : Fin d) :
    Vanishes K (fun n => commRow ρ (hε n) A q G i) := by
  have h₁ := (vanishes_error ρ hε hK hA hk (coord_smooth hg i).continuous.continuousOn ht).act
    hK (hq.continuousOn.mono (hk.trans hs))
  have h₂ := (vanishes_error ρ hε hK hA hk hg.continuous.continuousOn ht).act hK
    ((coord_smoothOn hq i).continuousOn.mono (hk.trans hs))
  have h₃ := vanishes_error ρ hε hK hA hk
    ((coord_smoothOn (field_smooth hq hg) i).continuousOn.mono hs) ht
  apply ((h₁.add h₂ hK).add h₃.neg hK).on hK
  intro n x hx
  have hm : MemLp G 2 (volume.restrict A) :=
    memLp_two_of_continuousOn hg.continuous.continuousOn (Subset.refl A) hA
  change _ = coord i (applyField q (regularize ρ hε A G n)) x -
    coord i (regularize ρ hε A (applyField q G) n) x
  simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
  rw [coord_field hq (regularize_smooth ρ hε hA hm n) (hs (hk hx)),
    coord_regularize ρ hε hs hg.contDiffOn i n (hr n x hx),
    coord_regularize ρ hε hs (field_smooth hq hg) i n (hr n x hx),
    coord_field hq hg (hs (hk hx))]
  change matrixAction d (q x) (_ - _) + matrixAction d (coord i q x) (_ - _) + _ = _
  rw [map_sub,map_sub]
  abel

theorem smooth_commutator (hK : IsCompact K) (hA : IsCompact A) (hk : K ⊆ A)
    (hs : A ⊆ Ω) (hq : ContDiffOn ℝ ∞ q Ω) (hg : ContDiff ℝ ∞ G) (ht : Tendsto ε atTop (𝓝 0))
    (hr : ∀ n, ∀ x ∈ K, closedBall x (ε n * ρ.radius) ⊆ interior A) :
    Tendsto (fun n => eLpNorm (commutator ρ hε A q G n) 2 (volume.restrict K)) atTop (𝓝 0) := by
  have hh := commRow_vanishes ρ hε hK hA hk hs hq hg ht hr
  have he := tendsto_finsetSum (a := fun _ => (0 : ℝ≥0∞)) Finset.univ (fun i _ => (hh i).tends)
  rw [Finset.sum_const_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le) ?_
  intro n
  let F := fun (i : Fin d) (x : Domain d) => commRow ρ (hε n) A q G i x i
  have heq : commutator ρ hε A q G n = ∑ i, F i := by
    funext x
    rw [commutator_sum, Finset.sum_apply]
  have hm (i : Fin d) : ContinuousOn (F i) K :=
    (EuclideanSpace.proj i : Domain d →L[ℝ] ℝ).continuous.comp_continuousOn ((hh i).continuous n)
  dsimp only
  rw [heq]
  exact (eLpNorm_sum_le (fun i _ => (hm i).aestronglyMeasurable hK.measurableSet)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum fun i _ =>
      eLpNorm_mono fun x => PiLp.norm_apply_le _ _)

end Curvature.Elliptic.DifferenceQuotient
