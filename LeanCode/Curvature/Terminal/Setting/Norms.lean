import Curvature.Extension.Classical.Data
import Curvature.Weighted.WeakCalculus.Product
import Curvature.Harmonic.Exterior.Low.Norms

/-!
# Component sums in a terminal chart

Definition 127.1 (`st:terminal-all:setting`). Derivatives in the
Sobolev square sum use one representative for each multi-index.
The array norm then sums the scalar norms. Ordered words are used
separately for pointwise differentiation.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Terminal

open Harmonic (X)
open Weighted (unweightedNorm derivative MemSobolev JetIndex vol StringIndex)
open Sobolev (directional coordinateDirections)

variable {ι : Type*} [Fintype ι]

def H (m : ℕ) (r : ℝ) (u : X → ι → ℝ) : ℝ≥0∞ :=
  ∑ i, unweightedNorm (Weighted.ball r) m (fun x => u x i)

def L (p : ℝ≥0∞) (r : ℝ) (u : X → ι → ℝ) : ℝ≥0∞ :=
  ∑ i, eLpNorm (fun x => u x i) p (vol (Weighted.ball r))

def word (u : X → ι → ℝ) (a : ℕ) (x : X) (i : ι) (σ : StringIndex a) : ℝ :=
  directional (Weighted.directions σ) (fun y => u y i) x

def magnitude (u : ι → ℝ) : ℝ := Real.sqrt (∑ i, u i ^ 2)

omit [Fintype ι] in
theorem word_zero (u : X → ι → ℝ) (i : ι) (x : X) :
    word u 0 x i Fin.elim0 = u x i := by
  simp [word,Weighted.directions,directional]

theorem ball_eq (r : ℝ) : (Weighted.ball r : Set X) = ball 0 r := by
  ext x
  simp [Weighted.ball,Metric.mem_ball,dist_zero_right]

variable {r R : ℝ} {U : Set X} {f : X → ℝ} {u : X → ι → ℝ}

theorem mem_scalar (ho : IsOpen U) (hu : Metric.closedBall (0:X) r ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) : MemSobolev (Weighted.ball r) m f := by
  have hc : ContDiffOn ℝ m f U :=
    hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have he : (Weighted.ball r : Set X) ⊆ closedBall 0 r := (ball_eq r).le.trans ball_subset_closedBall
  refine ⟨Weighted.classical_localSobolev (hc.mono (he.trans hu)),
    Weighted.unweightedNorm_finite_iff.mpr fun α => ?_⟩
  have ha := Weighted.mem_indices.mp α.property
  have hw := (Sobolev.classical_weak (U := Weighted.ball r) (hc.mono (he.trans hu)) α.val ha).1
  have hd := (Sobolev.directional_contDiffOn (k := 0)
    (vs := coordinateDirections α.val) ho hc (by simpa [Weighted.degree] using ha)).continuousOn
  rw [eLpNorm_congr_ae (Weighted.derivative_unique hw)]
  exact ((Sobolev.memLp_two_of_continuousOn (μ := volume) hd hu
    (isCompact_closedBall _ _)).mono_measure (Measure.restrict_mono_set _ he)).2

theorem finite_H (ho : IsOpen U) (hu : Metric.closedBall (0:X) r ⊆ U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun x => u x i) U) (m : ℕ) : H m r u < ⊤ := by
  rw [H,ENNReal.sum_lt_top]
  exact fun i _ => (mem_scalar ho hu (hf i) m).2

theorem scalar_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} (hr : r ≤ R) {s : ℕ} (hf : Weighted.LocalSobolev (Weighted.ball R) s f) :
    unweightedNorm (Weighted.ball r) s f ≤ unweightedNorm (Weighted.ball R) s f := by
  have hs : Weighted.ball r ≤ Weighted.ball R := fun _ hx => lt_of_lt_of_le hx hr
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedNorm_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [eLpNorm_congr_ae (hf.derivative_restrict hs (Weighted.mem_indices.mp i.property))]
  exact pow_le_pow_left₀ zero_le (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)) _

theorem H_mono (hr : r ≤ R) (ho : IsOpen U) (hu : Metric.closedBall (0:X) R ⊆ U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun x => u x i) U) (m : ℕ) : H m r u ≤ H m R u :=
  Finset.sum_le_sum fun i _ => scalar_mono hr (mem_scalar ho hu (hf i) m).1

end Curvature.Terminal
