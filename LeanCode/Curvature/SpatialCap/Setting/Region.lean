import Curvature.SpatialCap.Setting.Basic

/-!
# The comparison region and past graph

Definition 128.1 (`st:spatial-cap:setting`), (C3)–(C5), (C7) and
(C8). All graph norms below are on the actual graph with spatial
parameters. The closed sphere is retained in the cut at every time.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSpace ChartSmooth)
open Harmonic (X)
open ScalarRegion (column areaWeight timeAxis)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)

variable {p : Parameters}

structure Region (C : Cylinder p) where
  h : X → ℝ
  W : Set X
  openW : IsOpen W
  contains : closedBall (0:X) p.R₂ ⊆ W
  smooth : ContDiffOn ℝ ∞ h W
  heights : ∀ x ∈ closedBall (0:X) p.R₂, h x ∈ Ico (-p.ℓ) 0
  slope : ∀ x ∈ ball (0:X) p.R₂, ‖fderiv ℝ h x‖ ≤ p.Λ
  T₀ : X → ChartPoint
  unit : ∀ x ∈ ball (0:X) p.RV, C.g (h x,x) (T₀ x) (T₀ x) = -1
  normal : ∀ x ∈ ball (0:X) p.RV, ∀ v, C.g (h x,x) (T₀ x) (column (fderiv ℝ h x) v) = 0
  future : ∀ x ∈ ball (0:X) p.RV, C.g (h x,x) (C.T (h x,x)) (T₀ x) < 0
  tilt : ∀ x ∈ ball (0:X) p.RV, -C.g (h x,x) (C.T (h x,x)) (T₀ x) ≤ p.Λ
  comparison : ∀ x ∈ ball (0:X) p.RV,
    Comparable p.Λ (pullForm (column (fderiv ℝ h x)) (C.g (h x,x)))

namespace Region

variable {C : Cylinder p} (R : Region C)

def graph (x : X) := (R.h x,x)
def ΓU : Set ChartPoint := R.graph '' ball (0:X) p.RU
def strip : Set ChartPoint := {z ∈ p.K | R.h z.2 ≤ z.1}
def Ω : Set ChartPoint := {z ∈ R.strip | ‖z.2‖ ≤ p.R z.1}
def cut (s : ℝ) : Set X := {x | (s,x) ∈ R.Ω}
def metric (x : X) := pullForm (column (fderiv ℝ R.h x)) (C.g (R.graph x))
def density (x : X) := areaWeight (C.g (R.graph x)) (fderiv ℝ R.h x)
def graphVolume : Measure X :=
  (volume.restrict (ball (0:X) p.RV)).withDensity fun x => ENNReal.ofReal (R.density x)
def μU := R.graphVolume.restrict (ball (0:X) p.RU)
def graphMeasure : Measure ChartPoint := R.μU.map R.graph

theorem graph_sub : MapsTo R.graph (ball 0 p.R₂) p.K := by
  intro x hx
  have hh := R.heights x (ball_subset_closedBall hx)
  exact ⟨p.window_subset ⟨hh.1,hh.2.le⟩,hx⟩

theorem graph_derivative {x : X} (hx : x ∈ ball (0:X) p.R₂) :
    fderiv ℝ R.graph x = column (fderiv ℝ R.h x) := by
  have hh := (R.smooth.contDiffAt
    (R.openW.mem_nhds (R.contains (ball_subset_closedBall hx)))).differentiableAt (by simp)
  exact (hh.hasFDerivAt.prodMk (hasFDerivAt_id _)).fderiv

theorem cut_iff {s : ℝ} {x : X} :
    x ∈ R.cut s ↔ s ∈ p.window ∧ x ∈ closedBall (0:X) (p.R s) ∧ R.h x ≤ s := by
  constructor
  · intro hx
    exact ⟨⟨(R.heights _ (ball_subset_closedBall hx.1.1.2)).1.trans hx.1.2,hx.1.1.1.2⟩,
      mem_closedBall_zero_iff.mpr hx.2,hx.1.2⟩
  · rintro ⟨hs,hx,hh⟩
    exact ⟨⟨⟨p.window_subset hs,closedBall_subset_ball
      ((p.radius hs).2.trans_lt ((p.inner.trans p.outer).trans p.margin)) hx⟩,hh⟩,
      mem_closedBall_zero_iff.mp hx⟩

theorem cut_subset {s : ℝ} : R.cut s ⊆ ball (0:X) p.RU := by
  intro x hx
  obtain ⟨hs,hm,_⟩ := R.cut_iff.mp hx
  exact closedBall_subset_ball ((p.radius hs).2.trans_lt p.inner) hm

theorem compact : IsCompact R.Ω := by
  let K := p.window ×ˢ closedBall (0:X) p.R₁
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : R.Ω = {z ∈ K | R.h z.2 ≤ z.1} ∩ {z | ‖z.2‖ ≤ p.R z.1} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hs,hx,hh⟩ := R.cut_iff.mp (show z.2 ∈ R.cut z.1 from hz)
      exact ⟨⟨⟨hs,closedBall_subset_closedBall (p.radius hs).2 hx⟩,hh⟩,hz.2⟩
    · intro hz
      exact R.cut_iff.mpr ⟨hz.1.1.1,mem_closedBall_zero_iff.mpr hz.2,hz.1.2⟩
  have hh : ContinuousOn (fun z : ChartPoint => R.h z.2) K :=
    R.smooth.continuousOn.comp continuous_snd.continuousOn
      fun _ hz => R.contains (closedBall_subset_closedBall
        ((p.inner.trans p.outer).trans p.margin).le hz.2)
  rw [he]
  exact hk.of_isClosed_subset ((hk.isClosed.isClosed_le hh continuous_fst.continuousOn).inter
    (isClosed_le continuous_snd.norm (by unfold Parameters.R; fun_prop)))
      (fun _ hz => hz.1.1)

end Region
end Curvature.SpatialCap
