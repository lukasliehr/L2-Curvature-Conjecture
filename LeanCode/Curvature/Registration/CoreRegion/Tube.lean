import Curvature.Registration.WaveHit.Compose
import Curvature.Introduction.Development.Controlled

/-!
# Uniform product neighbourhoods of the compact labels

Step 2 of `st:fd217-1:registration`. Inside the target comparison domain
take one product box about the compact initial set. Shrink the common
source time so that the images stay in this box. The entire normal
segment preceding any such image then lies in the target domain.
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

include d in
theorem cap_box {O : Set M} (hK : IsCompact K) (ho : IsOpen O) (hi : ∀ x ∈ K, ι x ∈ O) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Set D.M, IsOpen V ∧ K ⊆ V ∧
      ∀ v ∈ Ico (0:ℝ) r, v ∈ J.carrier → ∀ x ∈ V, F (v,x) ∈ O := by
  let z : J := ⟨0,J.zero⟩
  have hm : ({z} : Set J) ×ˢ K ⊆ d.product.homeo ⁻¹' O := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    obtain rfl : s = z := hs
    change F (0,x) ∈ O
    rw [d.initial]; exact hi x hx
  obtain ⟨U,V,hu,hv,hm,hk,hs⟩ := generalized_tube_lemma isCompact_singleton hK
    (ho.preimage d.product.homeo.continuous) hm
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hm (mem_singleton z)))
  refine ⟨r,hr,V,hv,hk,fun v ht hj x hx => hs (a := (⟨v,hj⟩,x)) ⟨hsub ?_,hx⟩⟩
  rw [Metric.mem_ball,Subtype.dist_eq]
  change dist v 0 < r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact ht.2

include d d' in
theorem core_region (hK : IsCompact K) (he : Match I I' g g' t t' ι ι' a e)
    (hi : ∀ x ∈ K, ι x ∈ e.source) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, b < b₀ → Icc 0 b ⊆ J.carrier →
      ∀ x ∈ K, ∀ u ∈ Icc 0 b, F (u,x) ∈ e.source ∧
        ∀ v ∈ Icc 0 (t' (e (F (u,x)))), F' (v,d'.product.label (e (F (u,x)))) ∈ e.target := by
  have ht (x : D.M) (hx : x ∈ K) : ι' x ∈ e.target := by
    rw [← he.labels x (hi x hx)]
    exact e.map_source (hi x hx)
  obtain ⟨r,hr,V,hv,hk,hbox⟩ := cap_box d' hK e.open_target ht
  let W := (t' ⁻¹' Iio r) ∩ (d'.product.label ⁻¹' V)
  have ho : IsOpen W := (isOpen_Iio.preimage d'.space.slab.clock.continuous).inter
    (hv.preimage d'.product.homeo.symm.continuous.snd)
  have hw (x : D.M) (hx : x ∈ K) : ι x ∈ e.source ∩ e ⁻¹' W := by
    refine ⟨hi x hx,?_⟩
    rw [mem_preimage,he.labels x (hi x hx)]
    refine ⟨show t' (ι' x) < r by rw [d'.initial_clock]; exact hr,?_⟩
    rw [mem_preimage,← d'.initial x,show d'.product.label (F' (0,x)) = x from
      d'.product.label_map ⟨0,J'.zero⟩ x]
    exact hk hx
  obtain ⟨b₀,hb₀,U,_,hu,hsub⟩ := cap_box d hK (e.isOpen_inter_preimage ho) hw
  refine ⟨b₀,hb₀,fun b hb hj x hx u ht => ?_⟩
  obtain ⟨hsrc,hr',hV⟩ := hsub u ⟨ht.1,ht.2.trans_lt hb⟩ (hj ht) x (hu hx)
  refine ⟨hsrc,fun v h => hbox v ⟨h.1,h.2.trans_lt hr'⟩ ?_ _ hV⟩
  exact J'.connected.out J'.zero (d'.space.slab.values _) h

end Curvature.Registration.WaveHit
