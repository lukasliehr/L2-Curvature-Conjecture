import Curvature.Introduction.Propagation.Local.Cut
import Curvature.Introduction.Propagation.Local.Parameters

/-!
# Reduction to the local observer estimate on a single cut

For Lemma 1.27 (`st:fe001-1:local`), choose the length of the
comparison interval using only the stated low bounds and the
uniform constants of the exterior wave. Every comparison uses
the same physical cut and the same tolerance.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open Propagation
local notation "S" => 𝓘(ℝ,X)
universe u v w z

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

open Green.LogLapse (lapseCost one_le_lapseCost)

variable {m : ℕ} {C : ℝ} {b : J}

theorem finite_from_patches (hd : d.Smooth) (ha : d.Admissible)
    (he : D.AsymptoticallyFlat) (hb : 0 < b.val) (hc : 1 ≤ C)
    (hlow : ∀ s : J, s ≤ b → d.H s 0 ≤ ENNReal.ofReal C ∧ ENNReal.ofReal C⁻¹ ≤ d.radius s)
    (Q : Control D m)
    (htest : ∀ {T : ℝ} (P : CutDevelopment.{u,z} D T) {A : ℝ}, 0 ≤ A →
      T ≤ Q.duration A →
      (∀ y, lapse (𝓡∂ 4) P.g P.t y ≤ 1) →
      (∀ y, √(P.g y (P.dev.normalAcceleration y) (P.dev.normalAcceleration y)) ≤ A) →
      P.dev.patchTest Q.chart Q.r Q.a Q.δ Q.B Q.ε m) :
    ∃ T ∈ Ioc (0:ℝ) b.val, (⨆ s : J, ⨆ _ : s.val ∈ Icc 0 T, d.H s m) < ⊤ := by
  have hv := inv_pos.mpr (zero_lt_one.trans_le hc)
  let A := lapseCost C hv
  have hA : 0 ≤ A := zero_le_one.trans (one_le_lapseCost _ _)
  let T := min b.val (Q.duration A)
  have ht : 0 < T := lt_min hb (Q.duration_pos hA)
  have htb : T ≤ b.val := min_le_left _ _
  let c : J := ⟨T,J.connected.out J.zero b.property ⟨ht.le,htb⟩⟩
  obtain ⟨P,hP⟩ := d.finite_order_cut hd ha c ht
  have hl : P.dev.Provisional C C⁻¹ univ := by
    refine ⟨zero_le_one.trans hc,hv,fun s _ => ?_⟩
    have hs : s.val ∈ Icc 0 T := P.carrier.le s.property
    let u : J := ⟨s.val,J.connected.out J.zero c.property hs⟩
    have H := hlow u (hs.2.trans htb)
    have h := hP s u rfl
    have h₀ : P.dev.curvatureSize s = P.dev.H s 0 := (P.dev.space.H_zero s).symm
    rw [h₀,h.1,h.2]
    exact H
  have hp := htest P hA (min_le_right _ _) (P.dev.window_lapse P.admissible)
    (acceleration P.dev P.clock P.admissible he hl)
  have hf := P.dev.finite_end Q.chart Q.end_radius Q.buffer Q.compact Q.cutoff
    Q.small.1 Q.height Q.slope Q.waves hp P.compact
  refine ⟨T,⟨ht,htb⟩,lt_of_le_of_lt (iSup_le fun s => iSup_le fun hs => ?_) hf⟩
  exact ((hP (P.time hs) s rfl).1 m).symm.trans_le (le_iSup (fun u => P.dev.H u m) _)

end Curvature.Development
