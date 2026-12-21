import Curvature.Registration.StripData.Window
import Curvature.Introduction.Development.CompactWindow

/-!
# Physical windows under the standing hypotheses

Definition 120.20 (`st:fm181-3:scales`). The underlying development
and both full leaves are unchanged. The second alternative of the
window definition is supplied by condition (L) alone.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Global
open Harmonic (X)
open Temporal (Leaf)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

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
    {K v₀ : ℝ} (h : d.Standing) (hL : d.ConditionL) (b : J) (hb : 0 < b.val)
    (hp : d.Provisional K v₀ (Icc ⟨0,J.zero⟩ b))

theorem compact_prefix (J : Time.Forward) (b : J) :
    IsCompact (Icc (⟨0,J.zero⟩ : J) b) := by
  have he : Subtype.val '' Icc (⟨0,J.zero⟩ : J) b = Icc 0 b.val := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨hu.1,hu.2⟩
    · intro hx
      exact ⟨⟨x,J.connected.out J.zero b.property hx⟩,⟨hx.1,hx.2⟩,rfl⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,he]
  exact isCompact_Icc

include h hL hb hp in
theorem prefix_physical : d.PhysicalWindow K v₀ (Icc ⟨0,J.zero⟩ b) :=
  ⟨h.end_data,h.initial,h.volume,compact_prefix J b,ordConnected_Icc,
    ⟨⟨0,J.zero⟩,left_mem_Icc.mpr hb.le,b,right_mem_Icc.mpr hb.le,hb⟩,
    hp,Or.inr fun r _ => (hL r).1.2⟩

def prefixWindow {r : ℝ} (hr : 0 < r) : StripWindow.{u,v,w,z} K v₀ where
  D := D
  E := E
  H := H
  M := Y
  I := I
  J := J
  g := g
  t := t
  ι := ι
  F := F
  dev := d
  smooth := h.smooth
  U := Icc ⟨0,J.zero⟩ b
  window := prefix_physical d h hL b hb hp
  a := ⟨0,J.zero⟩
  b := b
  left := left_mem_Icc.mpr hb.le
  right := right_mem_Icc.mpr hb.le
  lt := hb
  r := r
  scale := hr

theorem prefix_transport {r : ℝ} (hr : 0 < r) :
    let W := prefixWindow d h hL b hb hp hr
    W.transport W.a W.b = d.transport b := by
  ext x
  exact ((prefixWindow d h hL b hb hp hr).transport_apply _ _ x).trans (d.transport_apply b x).symm

end Curvature.Registration.Global
