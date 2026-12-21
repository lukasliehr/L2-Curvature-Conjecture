import Curvature.Main.LowRecord
import Curvature.Registration.Global.Apriori
import Curvature.Registration.Global.Inputs
import Curvature.Introduction.Development.Cuts.Basic

/-!
# Smooth a priori bounds on the original full leaves

Proposition 137.43 (`st:main:a-priori`). The time and numerical
bounds are fixed by a low record before the initial datum. Only
order zero is required in the initial size test. This proposition
concerns an already given development, including a half-open time
interval. It constructs no further solution.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Main.LowRecord

open Harmonic (X)
open Temporal (Leaf)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

variable (L : LowRecord.{u,v,w,z,a,b})
    {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

attribute [local instance] Temporal.Space.leaf_countable

theorem derivative_le (s : J) : d.space.secondDerivativeSize s ≤ d.lowOrder s := by
  rw [d.lowOrder_eq]
  exact le_add_right (le_add_right le_rfl)

/-- The five estimates use Borel volume, the original observer and
the original weights. The last line is the whole intrinsic sum. -/
structure Bounds (s : J) : Prop where
  combined : d.curvatureSize s + d.space.secondDerivativeSize s ≤ ENNReal.ofReal L.C
  noncollapse : ENNReal.ofReal L.C⁻¹ ≤ d.radius s
  curvature : d.curvatureSize s ≤ ENNReal.ofReal L.S.CR * d.curvatureSize ⟨0,J.zero⟩
  volume : volumeRadius D.metric 1 / ENNReal.ofReal L.S.CV ≤ d.radius s
  intrinsic : d.lowOrder s ≤ ENNReal.ofReal (11*L.S.CR) * d.curvatureSize ⟨0,J.zero⟩

theorem bounds_of_global (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1)
    {s : J} (h : L.S.Bounds d s) : L.Bounds d s := by
  refine ⟨L.sum_bound hp d.initial_curvature_bound h.curvature
    ((derivative_le d s).trans h.intrinsic),(L.volume_bound hv).trans h.volume,
    h.curvature,?_,h.intrinsic⟩
  rw [div_eq_mul_inv,mul_comm,← ENNReal.ofReal_inv_of_pos L.S.CV_pos]
  exact h.volume

theorem apriori_on (he : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1)
    (hd : d.Smooth) (ha : d.Admissible) (ht : ∀ s : J, s.val ≤ L.T₀) (s : J) : L.Bounds d s := by
  have hh : d.Standing := ⟨he,hp.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.ofReal_pos.mpr L.positive).trans_le hv,hd⟩
  obtain ⟨hL,hf,hc,hr,hi⟩ := d.apriori_inputs ha
  have hfin : volumeRadius D.metric 1 < ⊤ := d.initial_radius ▸ (hf ⟨0,J.zero⟩).2
  exact L.bounds_of_global d hp hv (L.S.apriori d hh hL hf hc hr L.K₀_nonneg L.vStar_pos
    (L.initial_small hp hi) (L.initial_large hv hfin) ht s)

theorem apriori (he : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1) {t₁ : ℝ} (ht : t₁ ∈ Ioc (0:ℝ) L.T₀)
    (hJ : J.carrier = Icc 0 t₁ ∨ J.carrier = Ico 0 t₁)
    (hd : d.Smooth) (ha : d.Admissible) : ∀ s : J, L.Bounds d s := by
  apply L.apriori_on d he hp hv hd ha
  intro u
  rcases hJ with h|h
  · exact (h.subset u.property).2.trans ht.2
  · exact (h.subset u.property).2.le.trans ht.2

end Curvature.Main.LowRecord
