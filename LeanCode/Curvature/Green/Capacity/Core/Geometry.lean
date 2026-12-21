import Curvature.Green.Capacity.Chain
import Curvature.Green.Capacity.EndTrace

/-!
# An annulus in the distinguished end

Lemma `st:green:core-capacity`. The two-radius shell has a compact
inverse image and its interior has a uniform positive Euclidean
volume. Join the compact set to that shell using actual chart cubes.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Weighted (exterior)
open Capacity
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {N : ℕ} {R₀ Λ : ℝ} (A : AEEnds hg N R₀ Λ)

namespace Capacity

def R (R₀ : ℝ) := R₀ + 2
def ringSet (R₀ : ℝ) := annulus (R R₀ - 1) (R R₀ + 1)

theorem lower_radius (R₀ : ℝ) : R₀ < R R₀ - 1 := by unfold R; linarith
theorem increasing (R₀ : ℝ) : R R₀ - 1 < R R₀ + 1 := by linarith

theorem ring_finite (R₀ : ℝ) : volume (ringSet R₀) < ⊤ :=
  (measure_mono annulus_sub).trans_lt shell_compact.measure_lt_top

theorem ring_lower (h : 0 < R₀) :
    8 * π * (R R₀)^2 ≤ volume.real (ringSet R₀) := by
  rw [ringSet,EndTrace.annulus_volume (h.trans (lower_radius _)) (increasing _)]
  linarith only [Real.pi_pos]

def traceCost (R₀ Λ : ℝ) := R R₀ * Λ^(3/4:ℝ) / (R R₀ - 1) * (1 + 2 * √Λ)

theorem traceCost_lower (h : 0 < R₀) (hΛ : 1 ≤ Λ) : Λ^(3/4:ℝ) ≤ traceCost R₀ Λ := by
  have hh := h.trans (lower_radius _)
  have ht := Real.rpow_nonneg (zero_le_one.trans hΛ) (3/4:ℝ)
  have he : Λ^(3/4:ℝ) ≤ R R₀ * Λ^(3/4:ℝ) / (R R₀ - 1) := by
    rw [le_div_iff₀ hh,mul_comm (R R₀)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) ht
  exact he.trans (le_mul_of_one_le_right (ht.trans he)
    (le_add_of_nonneg_right (by positivity)))

def centerCost (R₀ Λ P : ℝ) :=
  traceCost R₀ Λ * (P+1) + √(R R₀) * Λ^(5/4:ℝ)

def coreCost (R₀ Λ P m : ℝ) :=
  P + √m / √(4 * π * (R R₀)^2) * centerCost R₀ Λ P

theorem centerCost_nonneg (h : 0 < R₀) (hΛ : 1 ≤ Λ) {P : ℝ} (hp : 0 ≤ P) :
    0 ≤ centerCost R₀ Λ P := by
  have h₀ := zero_lt_one.trans_le hΛ
  have hc := (Real.rpow_nonneg h₀.le _).trans (traceCost_lower h hΛ)
  unfold centerCost
  positivity

theorem coreCost_nonneg (h : 0 < R₀) (hΛ : 1 ≤ Λ) {P : ℝ} (hp : 0 ≤ P) (m : ℝ) :
    0 ≤ coreCost R₀ Λ P m :=
  add_nonneg hp (mul_nonneg (by positivity) (centerCost_nonneg h hΛ hp))

end Capacity

namespace AEEnds

def distinguished : Fin N := ⟨0,A.count⟩
def ringChart := A.chart A.distinguished
def band := A.ringChart.symm '' ringSet R₀

theorem ring_sub : ringSet R₀ ⊆ A.ringChart.target :=
  annulus_sub.trans (A.shell_sub A.distinguished (lower_radius _))

theorem band_open : IsOpen A.band :=
  A.ringChart.isOpen_image_symm_of_subset_target annulus_open A.ring_sub

theorem band_image : A.ringChart '' A.band = ringSet R₀ :=
  A.ringChart.image_symm_image_of_subset_target A.ring_sub

theorem band_sub : A.band ⊆ A.ringChart.source :=
  image_subset_iff.mpr fun _ hx => A.ringChart.map_target (A.ring_sub hx)

theorem band_compact : IsCompact (closure A.band) := by
  let Z := shell (R R₀-1) (R R₀+1)
  have hz : Z ⊆ A.ringChart.target := A.shell_sub A.distinguished (lower_radius _)
  have hk : IsCompact (A.ringChart.symm '' Z) :=
    shell_compact.image_of_continuousOn (A.ringChart.continuousOn_symm.mono hz)
  exact hk.of_isClosed_subset isClosed_closure (closure_minimal (image_mono annulus_sub) hk.isClosed)

theorem chain_for {K : Set M} (hk : IsCompact K) :
    ∃ s : Finset M, ∃ P : Chain g s, K ∪ closure A.band ⊆ P.region :=
  chain_cover hg (hk.union A.band_compact)

end AEEnds
end Curvature.Green
