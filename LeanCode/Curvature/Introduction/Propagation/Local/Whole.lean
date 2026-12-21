import Curvature.Introduction.Propagation.Local.Cut
import Curvature.Main.Higher

/-!
# Low bounds and improvement on each finite prefix

For Lemma 1.29 (`st:fe001-1:propagation`), apply the single low
record and higher choice to the half-space models of the actual
cuts. The development being estimated may have any ambient model.
The initial data and the quantitative bound do not change with the
length of the cut.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Main
open Harmonic (X)
open Temporal (Leaf)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

variable {L : LowRecord.{u,0,0,z,a,b}}
variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)
    {b₁ : ℝ} {m : ℕ}

theorem LowRecord.whole_low (L : LowRecord.{u,0,0,z,a,b})
    (he : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1)
    (hb : b₁ ∈ Ioc (0:ℝ) L.T₀) (hJ : J.carrier = Icc 0 b₁)
    (hd : d.Smooth) (ha : d.Admissible) (s : J) :
    d.H s 0 ≤ ENNReal.ofReal L.C ∧ ENNReal.ofReal L.C⁻¹ ≤ d.radius s := by
  let top : J := ⟨b₁,hJ.ge (right_mem_Icc.mpr hb.1.le)⟩
  obtain ⟨P,hP⟩ := d.finite_order_cut hd ha top hb.1
  let u := P.time (show s.val ∈ Icc 0 top.val from hJ.le s.property)
  have hc := L.apriori P.dev he hp hv hb (Or.inl P.carrier) P.clock P.admissible u
  have hh := hP u s rfl
  rw [← hh.1,← hh.2]
  have h₀ : P.dev.H u 0 = P.dev.curvatureSize u := P.dev.space.H_zero u
  exact ⟨h₀.trans_le (le_self_add.trans hc.combined),hc.noncollapse⟩

theorem HigherChoice.finite_improvement (H : HigherChoice L)
    (he : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1) (hm : 1 ≤ m) (hi : D.P m < ⊤)
    (hd : d.Smooth) (ha : d.Admissible) (u : J) (hu : u.val ∈ Ioc (0:ℝ) L.T₀)
    (hf : ∀ s : J, s ≤ u → d.H s m < ⊤) (s : J) (hs : s ≤ u) :
    d.H s m ≤ ENNReal.ofReal (H.A m) * D.P m := by
  obtain ⟨P,hP⟩ := d.finite_order_cut hd ha u hu.1
  have hfin (x : P.J) : P.dev.H x m < ⊤ := by
    have hx : x.val ∈ Icc 0 u.val := P.carrier.le x.property
    let y : J := ⟨x.val,J.connected.out J.zero u.property hx⟩
    exact ((hP x y rfl).1 m).trans_lt (hf y hx.2)
  let x := P.time (show s.val ∈ Icc 0 u.val from ⟨J.nonneg s.property,hs⟩)
  rw [← (hP x s rfl).1 m]
  exact H.estimate he hp hv hm hi hu P.carrier P.dev P.clock P.admissible hfin x

end Curvature.Main
