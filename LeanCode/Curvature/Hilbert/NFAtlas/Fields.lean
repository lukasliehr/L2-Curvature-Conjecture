import Curvature.Hilbert.NFAtlas.Source
import Curvature.ClassicalLapse.MixedPartials

/-!
# Time increments of the spatial metric entries

A finite spatial product rule proves joint continuity of the
differentiated source without prior control of its global norms.
The mixed partial lemma then applies on each full chart target.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

theorem product_regular {J : Set ℝ} {D : Set X} (ho : IsOpen D) {u v : ℝ → X → ℝ}
    (hu : ∀ t ∈ J, ContDiffOn ℝ ∞ (u t) D)
    (hv : ∀ t ∈ J, ContDiffOn ℝ ∞ (v t) D)
    (hc : SpatialRegular J D u) (hd : SpatialRegular J D v) :
    SpatialRegular J D (fun t x => u t x * v t x) := by
  intro α
  have hh (β : Index) (_ : β ∈ subindices α) :
      ContinuousOn (fun z : ℝ × X => (binomial α β : ℝ) *
        (classicalPartial β (u z.1) z.2 * classicalPartial (α-β) (v z.1) z.2)) (J ×ˢ D) :=
    continuousOn_const.mul ((hc β).mul (hd _))
  refine (continuousOn_finsetSum _ hh).congr ?_
  intro z hz
  have he := Mixed.product_open (ContinuousLinearMap.mul ℝ ℝ) axis ho
    (hu _ hz.1) (hv _ hz.1) α hz.2
  simp only [Mixed.derivs_axis,nsmul_eq_mul] at he
  exact he

theorem scalar_regular {J : Set ℝ} {D : Set X} (ho : IsOpen D) {u : ℝ → X → ℝ}
    (hu : ∀ t ∈ J, ContDiffOn ℝ ∞ (u t) D) (hc : SpatialRegular J D u) (a : ℝ) :
    SpatialRegular J D (fun t x => a * u t x) := by
  intro α
  refine (continuousOn_const (c := a) |>.mul (hc α)).congr ?_
  exact fun z hz => partial_post ho (hu _ hz.1) (a • ContinuousLinearMap.id ℝ ℝ) α hz.2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X} (a b : Fin 3)

include ht in
theorem metric_smooth :
    ContDiffOn ℝ ∞ (metricEntry F i a b t) (A.chart i).target :=
  RicciCoordinates.coord_regular (Harmonic.smooth_metricMatrix (F.metric t ht) (A.atlas i)) _ _

include ht in
theorem k_smooth : ContDiffOn ℝ ∞ (kEntry F i a b t) (A.chart i).target :=
  (component_smooth (A.atlas i) (kRegular F t ht 0) ![a,b]).congr (k_eq F t ht i a b).symm

include ht in
theorem n_smooth : ContDiffOn ℝ ∞ (lapseEntry F i t) (A.chart i).target :=
  (component_smooth (A.atlas i) (nRegular F t ht 0) Fin.elim0).congr
    (n_eq F t ht i Fin.elim0).symm

theorem metric_regular : SpatialRegular (Icc 0 d) (A.chart i).target (metricEntry F i a b) :=
  (F.g_reg i a b).1

include ht in
theorem source_smooth : ContDiffOn ℝ ∞ (source F i a b t) (A.chart i).target :=
  (contDiffOn_const.mul (n_smooth F t ht i)).mul (k_smooth F t ht i a b)

theorem source_regular : SpatialRegular (Icc 0 d) (A.chart i).target (source F i a b) := by
  have hn (s : ℝ) (hs : s ∈ Icc 0 d) := n_smooth F s hs i
  have hk (s : ℝ) (hs : s ∈ Icc 0 d) := k_smooth F s hs i a b
  have hm := scalar_regular (A.chart i).open_target hn (F.n_reg i) (-2)
  exact product_regular (A.chart i).open_target
    (fun s hs => contDiffOn_const.mul (hn s hs)) hk hm (F.k_reg i a b).1

theorem increment {t : ℝ} (ht : t ∈ Icc 0 d) (α : Index) (hx : x ∈ (A.chart i).target) :
    classicalPartial α (metricEntry F i a b t) x -
      classicalPartial α (metricEntry F i a b 0) x =
      (∫ u in (0:ℝ)..t, classicalPartial α (source F i a b u) x) ∧
    HasDerivWithinAt (fun u => classicalPartial α (metricEntry F i a b u) x)
      (classicalPartial α (source F i a b t) x) (Icc 0 d) t := by
  refine mixed_partials ordConnected_Icc (A.chart i).open_target
    (fun u hu => metric_smooth F u hu i a b) (fun u hu => source_smooth F u hu i a b)
    (metric_regular F i a b) (source_regular F i a b) ?_ α hx F.base_mem ht
  intro u hu y _
  exact (F.evolution u (interior_subset hu) ((A.chart i).symm y)
    (mfderiv I I (A.chart i).symm y (axis a))
    (mfderiv I I (A.chart i).symm y (axis b))).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)

end NFAtlas
end Curvature.ClassicalLapse
