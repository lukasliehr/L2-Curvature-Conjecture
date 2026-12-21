import Curvature.Registration.CoreRegion.Tube
import Curvature.Registration.IntegratedLapse

/-!
# Source hits and the chosen height

For Step 1 of `st:P0-match:causal:local`, only the source segment is
required for a hit. The stronger registration property yields such a
hit together with a witness carrying both segments. The height is a
total function whose specification is used where a hit exists.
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
    {e e' : OpenPartialHomeomorph M M'} {a b s r r' : ℝ} {x : D.M}

def OneHit (_d : Development D I J g t ι F) (_d' : Development D I' J' g' t' ι' F')
    (a b s : ℝ) (x : D.M) (r : ℝ) : Prop :=
  r ∈ Ioo 0 b ∧ ∃ e : OpenPartialHomeomorph M M',
    Match I I' g g' t t' ι ι' a e ∧ (∀ v ∈ Icc 0 r, F (v,x) ∈ e.source) ∧ t' (e (F (r,x))) = s

def height (a b s : ℝ) (x : D.M) : ℝ := Classical.epsilon (OneHit d d' a b s x)

theorem height_spec (hh : ∃ r, OneHit d d' a b s x r) :
    OneHit d d' a b s x (height d d' a b s x) :=
  Classical.epsilon_spec hh

theorem height_hit (hs : s ∈ J'.carrier) (hh : Hit I I' g g' t t' ι ι' F F' a b s x) :
    OneHit d d' a b s x (height d d' a b s x) := by
  obtain ⟨r,hr,y,e,he,hseg,_,hF⟩ := hh
  exact height_spec d d' ⟨r,hr,e,he,hseg,by rw [hF,d'.product.level s hs]⟩

include d in
/-- A common neighbourhood in the time and spatial variables on
which all preceding segments are still contained in the open set. -/
theorem segment_near {O : Set M} (hJ : Icc (0:ℝ) b ⊆ J.carrier) (ho : IsOpen O)
    (hr : r ∈ Ioo 0 b) (hseg : ∀ v ∈ Icc 0 r, F (v,x) ∈ O) :
    ∀ᶠ z : ℝ × D.M in 𝓝 (r,x), z.1 ∈ Ioo 0 b ∧ ∀ v ∈ Icc 0 z.1, F (v,z.2) ∈ O := by
  have hi := (Icc_subset_Icc_right hr.2.le).trans hJ
  let B : Set J := Subtype.val ⁻¹' Icc (0:ℝ) r
  have hB : IsCompact B := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hi)]
    exact isCompact_Icc
  have hsub : B ×ˢ {x} ⊆ d.product.homeo ⁻¹' O := by
    rintro ⟨u,y⟩ ⟨hu,(rfl : y = x)⟩
    exact hseg u.val hu
  obtain ⟨U,V,hU,hV,hB',hx,hs⟩ := generalized_tube_lemma hB isCompact_singleton
    (ho.preimage d.product.homeo.continuous) hsub
  let t₀ : J := ⟨r,hi (right_mem_Icc.mpr hr.1.le)⟩
  have ht₀ : t₀ ∈ B := right_mem_Icc.mpr hr.1.le
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hB' ht₀))
  have hm : (Ioo 0 b ∩ Iio (r+δ)) ×ˢ V ∈ 𝓝 (r,x) :=
    ((isOpen_Ioo.inter isOpen_Iio).prod hV).mem_nhds ⟨⟨hr,lt_add_of_pos_right _ hδ⟩,hx rfl⟩
  filter_upwards [hm] with z hz
  refine ⟨hz.1.1,fun v hv => ?_⟩
  let u : J := ⟨v,hJ ⟨hv.1,hv.2.trans hz.1.1.2.le⟩⟩
  refine hs (a := (u,z.2)) ⟨?_,hz.2⟩
  rcases le_total v r with h|h
  · exact hB' (show u ∈ B from ⟨hv.1,h⟩)
  · apply hd
    rw [Metric.mem_ball,Subtype.dist_eq]
    change dist v r < δ
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_lt_iff_lt_add'.mpr (hv.2.trans_lt hz.1.2)

end Curvature.Registration.WaveHit
