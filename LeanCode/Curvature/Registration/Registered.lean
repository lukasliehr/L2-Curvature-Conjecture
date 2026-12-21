import Curvature.Registration.CoreRegion

/-!
# The two normal segments at every label

For `st:fd217-1:registration`, use one record for each order of the
two developments, with the same three widths. All comparisons take
place in the original developments, including on the initial faces.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E E' H H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I' M'}
    {t : M → ℝ} {t' : M' → ℝ} {ι : D.M → M} {ι' : D.M → M'}
    {F : ℝ × D.M → M} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I' J' g' t' ι' F')
    {e : OpenPartialHomeomorph M M'} {a b s : ℝ} {K : Set D.M}

structure Registered (d : Development D I J g t ι F) (_d' : Development D I' J' g' t' ι' F')
    (a b w : ℝ) : Prop where
  positive : 0 < w
  width : w < b
  time : b ≤ a
  interval : Icc 0 a ⊆ J.carrier
  lapse : ∀ p : M, t p ∈ Icc 0 a → Curvature.lapse I g t p ≤ 1
  deficit : Tendsto (d.lapseDeficit b) (cocompact D.M) (𝓝 0)
  hit : ∀ x : D.M, ∀ s ∈ Ioo (0:ℝ) w, Hit I I' g g' t t' ι ι' F F' a b s x

variable {d d'} {w : ℝ} (h : Registered d d' a b w)
include h

theorem Registered.segment : Icc 0 b ⊆ J.carrier :=
  (Icc_subset_Icc_right h.time).trans h.interval

theorem Registered.mem (hs : s ∈ Ioo (0:ℝ) w) : s ∈ J.carrier :=
  h.segment ⟨hs.1.le,hs.2.le.trans h.width.le⟩

theorem Registered.rate : ∀ v ∈ Icc (0:ℝ) b, ∀ x, d.product.rate x v ≤ 1 := by
  intro v hv x
  apply h.lapse
  rw [d.product.level v (h.segment hv)]
  exact ⟨hv.1,hv.2.trans h.time⟩

theorem Registered.lapse_bounds (p : M) (hp : t p ∈ Icc 0 a) :
    0 < Curvature.lapse I g t p ∧ Curvature.lapse I g t p ≤ 1 :=
  ⟨d.space.slab.lapse_pos p,h.lapse _ hp⟩

end Curvature.Registration.WaveHit
