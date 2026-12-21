import Curvature.Main.Apriori

/-!
# A higher choice at a low record

Definition 137.44 (`st:xt-208:higher-choice`). All order constants
are selected before any physical input. The guarantee for order m
uses finiteness of that initial order and of the corresponding sum
on each included leaf. It assumes no time-uniform higher bound.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Main

open Harmonic (X)
open Temporal (Leaf)
open Registration (PhysicalPrefix)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

variable (L : LowRecord.{u,v,w,z,a,b})

/-- The extra value at index zero is ignored. -/
structure HigherChoice where
  A : ℕ → ℝ
  positive : ∀ m : ℕ, 1 ≤ m → 0 < A m
  estimate : ∀ {D : MaximalData.{u}}, D.AsymptoticallyFlat →
    D.P 0 ≤ ENNReal.ofReal L.M → ENNReal.ofReal L.v ≤ volumeRadius D.metric 1 →
    ∀ {m : ℕ}, 1 ≤ m → D.P m < ⊤ → ∀ {b : ℝ}, b ∈ Ioc (0:ℝ) L.T₀ →
    ∀ {J : Time.Forward}, J.carrier = Icc 0 b →
    ∀ {E : Type v} {H : Type w} {Y : Type z}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
      [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
      {g : BilinearField I Y} {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
      [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
      [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
      (d : Development D I J g t ι F), d.Smooth → d.Admissible →
        (∀ s : J, d.H s m < ⊤) → ∀ s : J, d.H s m ≤ ENNReal.ofReal (A m) * D.P m

namespace LowRecord

abbrev higherRadius := L.W.higher.r L.C_pos.le (inv_pos.mpr L.C_pos)

theorem higherRadius_mem :
    L.higherRadius ∈ Ioc (0:ℝ) (min 1 ((L.W.η/(1+11*L.C))^2)) :=
  L.W.higher.r_range _ _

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

theorem physical_window (he : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1) {b : ℝ} (hb : b ∈ Ioc (0:ℝ) L.T₀)
    (hJ : J.carrier = Icc 0 b) (hd : d.Smooth) (ha : d.Admissible) :
    d.PhysicalWindow L.C L.C⁻¹ univ := by
  let t : J := ⟨b,hJ.symm ▸ right_mem_Icc.mpr hb.1.le⟩
  have hc : IsCompact (univ : Set J) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,image_univ,Subtype.range_coe,hJ]
    exact isCompact_Icc
  refine ⟨he,hp.trans_lt ENNReal.ofReal_lt_top,(ENNReal.ofReal_pos.mpr L.positive).trans_le hv,
    hc,ordConnected_univ,⟨⟨0,J.zero⟩,mem_univ _,t,mem_univ _,hb.1⟩,
    ⟨L.C_pos.le,inv_pos.mpr L.C_pos,?_⟩,Or.inl ha⟩
  intro s _
  have h := L.apriori d he hp hv hb (Or.inl hJ) hd ha s
  exact ⟨le_self_add.trans h.combined,h.noncollapse⟩

def physicalPrefix (he : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1) {b : ℝ} (hb : b ∈ Ioc (0:ℝ) L.T₀)
    (hJ : J.carrier = Icc 0 b) (hd : d.Smooth) (ha : d.Admissible) {m : ℕ}
    (hi : D.P m < ⊤) (hf : ∀ s : J, d.H s m < ⊤) :
    PhysicalPrefix.{u,v,w,z} L.C L.C⁻¹ L.T₀ L.W.η L.higherRadius m :=
  PhysicalPrefix.ofWindow (L.physical_window d he hp hv hb hJ hd ha) hd ha hb hJ
    L.W.size L.higherRadius_mem hi hf

end LowRecord
end Curvature.Main
