import Curvature.Registration.HitLabels.Velocity
import Curvature.Registration.HitHeight.Basic

/-!
# An open set of agreement of the two clocks

For step 3 of `st:P0-match:causal:local` use the upper bound on the
target clock as part of the open set in the segment lemma. This gives
a slightly longer segment for every label in a common neighbourhood.
The resulting equality of clock germs holds even on the initial face.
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

variable {w : ℝ} {x : D.M} (h : Registered d d' a b w) (h' : Registered d' d a b w)
    (htime : ∀ s ∈ Ioo (0:ℝ) w, ∀ x r, OneHit d d' a b s x r → r = s)
    (he : Match I I' g g' t t' ι ι' a e)

include h h' he

private theorem longer_segments (hs : s ∈ Ioo 0 w)
    (hseg : ∀ v ∈ Icc 0 s, F (v,x) ∈ e.source) (hend : t' (e (F (s,x))) = s) :
    ∃ r ∈ Ioo s b, ∃ U : Set D.M, IsOpen U ∧ x ∈ U ∧
      ∀ z ∈ U, ∀ v ∈ Icc 0 r, F (v,z) ∈ e.source ∧ t' (e (F (v,z))) < w := by
  let O := e.source ∩ e ⁻¹' (t' ⁻¹' Iio w)
  have ho : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source
    (isOpen_Iio.preimage d'.space.slab.clock.continuous)
  have hsb := hs.2.trans h.width
  have hm := (clock_segment d d' he h'.lapse hs.1.le
    ((Icc_subset_Icc_right hsb.le).trans h.segment) hseg).2.1
  have hh (v) (hv : v ∈ Icc 0 s) : F (v,x) ∈ O :=
    ⟨hseg _ hv,(hm.monotoneOn hv (right_mem_Icc.mpr hs.1.le) hv.2).trans_lt
      (hend.trans_lt hs.2)⟩
  have hN := segment_near d h.segment ho ⟨hs.1,hsb⟩ hh
  obtain ⟨A,U,ha,hsA,hu,hx,H⟩ := mem_nhds_prod_iff'.mp hN
  obtain ⟨l,u,hlu,hh'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ha.mem_nhds hsA)
  obtain ⟨r,hr,hr'⟩ := exists_between hlu.2
  have hrA := hh' (show r ∈ Ioo l u from ⟨hlu.1.trans hr,hr'⟩)
  have hb : (r,x) ∈ A ×ˢ U := ⟨hrA,hx⟩
  refine ⟨r,⟨hr,(H hb).1.2⟩,U,hu,hx,fun z hz => ?_⟩
  exact (H (show (r,z) ∈ A ×ˢ U from ⟨hrA,hz⟩)).2

include htime

theorem clock_tube (hs : s ∈ Ioo 0 w)
    (hseg : ∀ v ∈ Icc 0 s, F (v,x) ∈ e.source) (hend : t' (e (F (s,x))) = s) :
    ∃ r ∈ Ioo s b, ∃ U : Set D.M, IsOpen U ∧ x ∈ U ∧
      ∀ z ∈ U, ∀ v ∈ Ico 0 r, F (v,z) ∈ e.source ∧ t' ∘ e =ᶠ[𝓝 (F (v,z))] t := by
  obtain ⟨r,hr,U,ho,hx,H⟩ := longer_segments d d' h h' he hs hseg hend
  have hr₀ := hs.1.trans hr.1
  have hI := (Icc_subset_Icc_right hr.2.le).trans h.segment
  have hclock (z) (hz : z ∈ U) (v) (hv : v ∈ Icc 0 r) : t' (e (F (v,z))) = v := by
    have h₀ : t' (e (F (0,z))) = 0 := by
      have hh := (H z hz 0 (left_mem_Icc.mpr hr₀.le)).1
      rw [d.initial] at hh
      rw [d.initial,he.labels z hh,d'.initial_clock]
    rcases hv.1.eq_or_lt with h₁|h₁
    · rwa [← h₁]
    have hm := (clock_segment d d' he h'.lapse hr₀.le hI (x := z)
      (fun u hu => (H z hz u hu).1)).2.1
    have hpos := h₀.symm.trans_lt (hm (left_mem_Icc.mpr hr₀.le) hv h₁)
    exact (htime _ ⟨hpos,(H z hz v hv).2⟩ z v
      ⟨⟨h₁,hv.2.trans_lt hr.2⟩,e,he,fun u hu => (H z hz u ⟨hu.1,hu.2.trans hv.2⟩).1,rfl⟩).symm
  let W := (t ⁻¹' Iio r) ∩ d.product.label ⁻¹' U
  have hw : IsOpen W := (isOpen_Iio.preimage d.space.slab.clock.continuous).inter
    (ho.preimage d.product.homeo.symm.continuous.snd)
  have heq : EqOn (t' ∘ e) t W := by
    intro p hp
    have hf := d.product.homeo.apply_symm_apply p
    rw [d.inverse_product] at hf
    change F (t p,d.product.label p) = p at hf
    have ht := hclock _ hp.2 (t p) ⟨J.nonneg (d.space.slab.values p),le_of_lt hp.1⟩
    rwa [hf] at ht
  refine ⟨r,hr,U,ho,hx,fun z hz v hv => ⟨(H z hz v ⟨hv.1,hv.2.le⟩).1,
    heq.eventuallyEq_of_mem (hw.mem_nhds ?_)⟩⟩
  have hj := hI (show v ∈ Icc 0 r from ⟨hv.1,hv.2.le⟩)
  refine ⟨show t (F (v,z)) < r by rw [d.product.level v hj]; exact hv.2,?_⟩
  rwa [mem_preimage,show d.product.label (F (v,z)) = z from d.product.label_map ⟨v,hj⟩ z]

end Curvature.Registration.WaveHit
