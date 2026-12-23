import Curvature.Optical.Lapse.Background
import Curvature.Optical.ShortNull.Slab.Basic
import Curvature.Sobolev.CoordinateSobolev

/-!
# The sixth power on a closed strip, compact spatial support

First half of the proof of Lemma `st:short-null:euclidean`. A length `a` on `[t₀,t₁] × ℝ²` has the
derivative lengths `d` and `e` when its square is `C¹` up to both ends and
`|∂_t a²| ≤ 2ad`, `|∂_v a²| ≤ 2|v|ae`. This holds for a scalar function and for a section of a
metric bundle, also at the zeros of the section. The coordinate inequality applied to `a⁴` and
Hölder's inequality give `X⁴ ≤ A⁴ + 4X³B` for the sixth norm `X`, the initial fourth norm `A` and
the sum `B` of the two derivative norms. This implies `X ≤ A + 4B`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (X)
open Sobolev (axis)
open Sobolev.Grid (Triple slab slabVolume)

variable {t₀ t₁ : ℝ}

section Coordinates

/-- The coordinates `(t,y₁,y₂)` of a point of the strip. -/
private def coords : Triple ≃L[ℝ] ℝ × X :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Sobolev.Grid.plane

private theorem coords_time : coords ((1:ℝ),((0:ℝ),(0:ℝ))) = ((1:ℝ),(0:X)) :=
  Prod.ext rfl (Sobolev.Grid.plane.map_zero)

private theorem coords_axis : coords ((0:ℝ),((1:ℝ),(0:ℝ))) = ((0:ℝ),(axis 0 : X)) ∧
    coords ((0:ℝ),((0:ℝ),(1:ℝ))) = ((0:ℝ),(axis 1 : X)) := by
  have h (p : ℝ × ℝ) : Sobolev.Grid.plane p 0 = p.1 := prependTime_first _ _
  have h' (p : ℝ × ℝ) : Sobolev.Grid.plane p 1 = p.2 :=
    (concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr p.1)
      ((OrthonormalBasis.singleton (Fin 1) ℝ).repr p.2) 0).trans
        (OrthonormalBasis.singleton_repr _ _)
  constructor <;> refine Prod.ext rfl (PiLp.ext fun i => ?_) <;>
    · change Sobolev.Grid.plane _ i = _
      fin_cases i
      · exact (h _).trans (by simp [axis])
      · exact (h' _).trans (by simp [axis])

private theorem coords_preserving :
    MeasurePreserving coords (slabVolume (Icc t₀ t₁)) (volume.restrict (Strip t₀ t₁)) := by
  have h : (volume : Measure (ℝ × X)).restrict (Strip t₀ t₁) =
      (volume.restrict (Icc t₀ t₁)).prod volume := (Measure.restrict_prod_eq_prod_univ _).symm
  rw [h]
  exact (MeasurePreserving.id _).prod Sobolev.Grid.volume_plane

/-- The coordinate inequality on the strip for one common bound of the derivative terms. -/
theorem strip_coordinate (hlt : t₀ < t₁) {v : ℝ × X → ℝ} (hv : ContDiffOn ℝ 1 v (Strip t₀ t₁))
    {K : Set X} (hK : IsCompact K) (h₀ : ∀ t ∈ Icc t₀ t₁, ∀ y ∉ K, v (t,y) = 0) {A T : ℝ≥0∞}
    (hA : eLpNorm (fun y => v (t₀,y)) 1 volume ≤ A)
    (ht : eLpNorm (fun z => fderivWithin ℝ v (Strip t₀ t₁) z ((1,0) : ℝ × X)) 1
      (volume.restrict (Strip t₀ t₁)) ≤ T)
    (hy : ∀ i : Fin 2, eLpNorm (fun z => fderivWithin ℝ v (Strip t₀ t₁) z
      ((0,axis i) : ℝ × X)) 1 (volume.restrict (Strip t₀ t₁)) ≤ T) :
    eLpNorm v (3/2) (volume.restrict (Strip t₀ t₁)) ≤ A + T := by
  have hs : coords ⁻¹' Strip t₀ t₁ = slab (Icc t₀ t₁) := by
    ext p
    exact Iff.rfl
  have hu : UniqueDiffOn ℝ (Strip t₀ t₁) := (uniqueDiffOn_Icc hlt).prod uniqueDiffOn_univ
  have hc : ContDiffOn ℝ 1 (v ∘ coords) (slab (Icc t₀ t₁)) := by
    rw [← hs]
    exact hv.comp_continuousLinearMap (coords : Triple →L[ℝ] ℝ × X)
  have hd (u : Triple) : eLpNorm (fun q => fderivWithin ℝ (v ∘ coords) (slab (Icc t₀ t₁)) q u) 1
      (slabVolume (Icc t₀ t₁)) = eLpNorm (fun z => fderivWithin ℝ v (Strip t₀ t₁) z (coords u)) 1
        (volume.restrict (Strip t₀ t₁)) := by
    have hm : AEStronglyMeasurable (fun z => fderivWithin ℝ v (Strip t₀ t₁) z (coords u))
        (volume.restrict (Strip t₀ t₁)) :=
      ((hv.continuousOn_fderivWithin hu le_rfl).clm_apply
        continuousOn_const).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    rw [← eLpNorm_comp_measurePreserving hm coords_preserving]
    refine eLpNorm_congr_ae ?_
    filter_upwards [coords_preserving.quasiMeasurePreserving.ae
      (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ))] with q hq
    have hq' : UniqueDiffWithinAt ℝ (coords ⁻¹' Strip t₀ t₁) q :=
      ((uniqueDiffOn_Icc hlt).prod uniqueDiffOn_univ : UniqueDiffOn ℝ (slab (Icc t₀ t₁))) q hq
    rw [← hs,coords.comp_right_fderivWithin hq']
    rfl
  have h := Sobolev.Grid.coordinate_sobolev_slab hlt hc
    ⟨Sobolev.Grid.plane ⁻¹' K,Sobolev.Grid.plane.toHomeomorph.isCompact_preimage.mpr hK,
      fun t ht p hp => h₀ t ht _ hp⟩
  dsimp only at h
  have hi : eLpNorm (fun p : ℝ × ℝ => (v ∘ coords) (t₀,p)) 1 volume ≤ A := by
    have hm : AEStronglyMeasurable (fun y : X => v (t₀,y)) volume :=
      (hv.continuousOn.comp_continuous (Continuous.prodMk_right t₀)
        fun y => ⟨left_mem_Icc.mpr hlt.le,trivial⟩).aestronglyMeasurable
    exact (eLpNorm_comp_measurePreserving hm Sobolev.Grid.volume_plane).trans_le hA
  rw [eLpNorm_comp_measurePreserving (hv.continuousOn.aestronglyMeasurable
    (measurableSet_Icc.prod MeasurableSet.univ)) coords_preserving,hd,hd,hd,coords_time,
    coords_axis.1,coords_axis.2] at h
  refine h.trans ?_
  have hT : T ≤ A + T := le_add_self
  calc
    _ ≤ ((A + T) * (A + T) * (A + T)) ^ (1/3:ℝ) := by
      gcongr
      · exact (hy 0).trans hT
      · exact (hy 1).trans hT
    _ = A + T := by
      rw [← pow_three',← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
      norm_num

end Coordinates

/-- A length on the closed strip with its derivative lengths in time and in the two spatial
directions. -/
structure StripMagnitude (t₀ t₁ : ℝ) (a d e : ℝ × X → ℝ) : Prop where
  nonneg : ∀ z ∈ Strip t₀ t₁, 0 ≤ a z
  smooth : ContDiffOn ℝ 1 (fun z => a z ^ 2) (Strip t₀ t₁)
  time : ∀ z ∈ Strip t₀ t₁,
    |fderivWithin ℝ (fun z => a z ^ 2) (Strip t₀ t₁) z ((1,0) : ℝ × X)| ≤ 2 * a z * d z
  space : ∀ z ∈ Strip t₀ t₁, ∀ v : X,
    |fderivWithin ℝ (fun z => a z ^ 2) (Strip t₀ t₁) z ((0,v) : ℝ × X)| ≤ 2 * ‖v‖ * a z * e z

namespace StripMagnitude

variable {a d e : ℝ × X → ℝ} (h : StripMagnitude t₀ t₁ a d e)

local notation "μ₀" => Measure.restrict volume (Strip t₀ t₁)

theorem strip_measurable : MeasurableSet (Strip t₀ t₁) := measurableSet_Icc.prod MeasurableSet.univ

theorem strip_ae : ∀ᵐ z ∂μ₀, z ∈ Strip t₀ t₁ := ae_restrict_mem strip_measurable

include h

theorem continuousOn : ContinuousOn a (Strip t₀ t₁) :=
  h.smooth.continuousOn.sqrt.congr fun z hz => (Real.sqrt_sq (h.nonneg z hz)).symm

theorem measurable : AEStronglyMeasurable a μ₀ :=
  h.continuousOn.aestronglyMeasurable strip_measurable

/-- The initial value is continuous. -/
theorem initial (hlt : t₀ < t₁) : Continuous fun y : X => a (t₀,y) :=
  h.continuousOn.comp_continuous (Continuous.prodMk_right t₀)
    fun _ => ⟨left_mem_Icc.mpr hlt.le,trivial⟩

/-- The Hölder bound for one derivative of the fourth power. -/
private theorem fourth_rate (hlt : t₀ < t₁) {u : ℝ × X} {r : ℝ × X → ℝ}
    (hr : AEStronglyMeasurable r μ₀) (hu : ∀ z ∈ Strip t₀ t₁,
      |fderivWithin ℝ (fun z => a z ^ 2) (Strip t₀ t₁) z u| ≤ 2 * a z * |r z|) :
    eLpNorm (fun z => fderivWithin ℝ (fun z => (a z ^ 2) ^ 2) (Strip t₀ t₁) z u) 1 μ₀ ≤
      4 * eLpNorm a 6 μ₀ ^ 3 * eLpNorm r 2 μ₀ := by
  have hU : UniqueDiffOn ℝ (Strip t₀ t₁) := (uniqueDiffOn_Icc hlt).prod uniqueDiffOn_univ
  have ha := h.measurable
  have hh := Lapse.holder (μ := μ₀) (p := 2) (q := 2) (r := 1) (𝕜 := ℝ)
    (φ := fun z => a z ^ 3) (f := r) (by rw [ENNReal.inv_two_add_inv_two,inv_one]) (ha.pow 3) hr
  have hc : eLpNorm (fun z => a z ^ 3) 2 μ₀ = eLpNorm a 6 μ₀ ^ 3 := by
    have hn := eLpNorm_norm_rpow (p := 2) (μ := μ₀) a (q := 3) three_pos
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal 3 = 6 by
      rw [ENNReal.ofReal_ofNat]; norm_num] at hn
    rw [← ENNReal.rpow_natCast]
    refine Eq.trans (eLpNorm_congr_norm_ae (.of_forall fun z => ?_)) hn
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖a z‖ ^ (3:ℝ)),norm_pow]
    exact (Real.rpow_natCast _ 3).symm
  rw [hc] at hh
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hh _)
  rw [show (4 : ℝ≥0∞) = ‖(4:ℝ)‖ₑ by rw [Real.enorm_of_nonneg (by norm_num)]; norm_num,
    ← eLpNorm_const_smul]
  refine eLpNorm_mono_ae (strip_ae.mono fun z hz => ?_)
  have hq := (h.smooth.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
  have hd : fderivWithin ℝ (fun z => (a z ^ 2) ^ 2) (Strip t₀ t₁) z u =
      2 * a z ^ 2 * fderivWithin ℝ (fun z => a z ^ 2) (Strip t₀ t₁) z u := by
    rw [(hq.pow 2).fderivWithin (hU z hz)]
    simp
  have h₀ := h.nonneg z hz
  rw [hd,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * a z ^ 2 * (2 * a z * |r z|) := by gcongr; exact hu z hz
    _ = ‖((4:ℝ) • ((fun z => a z ^ 3) • r)) z‖ := by
      change _ = ‖4 * (a z ^ 3 * r z)‖
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a z ^ 3),
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      ring

/-- A length with uniformly compact spatial support has finite norms. -/
private theorem finite_six {K : Set X} (hK : IsCompact K)
    (h₀ : ∀ t ∈ Icc t₀ t₁, ∀ y ∉ K, a (t,y) = 0) : eLpNorm a 6 μ₀ < ⊤ := by
  have hc : IsCompact (Icc t₀ t₁ ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (h.continuousOn.mono fun z hz => ⟨hz.1,trivial⟩)
  have hb : eLpNorm a 6 μ₀ ≤ eLpNorm ((Icc t₀ t₁ ×ˢ K).indicator fun _ => B) 6 μ₀ := by
    refine eLpNorm_mono_ae (strip_ae.mono fun z hz => ?_)
    by_cases hz' : z.2 ∈ K
    · have hm : z ∈ Icc t₀ t₁ ×ˢ K := ⟨hz.1,hz'⟩
      rw [indicator_of_mem hm]
      exact (hB z hm).trans (le_abs_self B)
    · rw [show a z = 0 from h₀ z.1 hz.1 z.2 hz',norm_zero]
      exact norm_nonneg _
  refine hb.trans_lt (memLp_indicator_const 6 hc.measurableSet B (.inr ?_)).2
  exact ((Measure.restrict_apply_le _ _).trans_lt hc.measure_lt_top).ne

/-- The strip estimate for a length of uniformly compact spatial support. -/
theorem compact_six (hlt : t₀ < t₁) (hd : AEStronglyMeasurable d μ₀)
    (he : AEStronglyMeasurable e μ₀) {K : Set X} (hK : IsCompact K)
    (h₀ : ∀ t ∈ Icc t₀ t₁, ∀ y ∉ K, a (t,y) = 0) :
    eLpNorm a 6 μ₀ ≤ eLpNorm (fun y => a (t₀,y)) 4 volume +
      4 * (eLpNorm d 2 μ₀ + eLpNorm e 2 μ₀) := by
  set x := eLpNorm a 6 μ₀
  set A := eLpNorm (fun y => a (t₀,y)) 4 volume
  set B := eLpNorm d 2 μ₀ + eLpNorm e 2 μ₀
  have hx : x ≠ ⊤ := (h.finite_six hK h₀).ne
  have hv : ContDiffOn ℝ 1 (fun z => (a z ^ 2) ^ 2) (Strip t₀ t₁) := h.smooth.pow 2
  have hA : eLpNorm (fun y : X => (a (t₀,y) ^ 2) ^ 2) 1 volume ≤ A ^ 4 := by
    have hn := eLpNorm_norm_rpow (p := 1) (μ := (volume : Measure X)) (fun y => a (t₀,y)) (q := 4)
      (by norm_num)
    rw [one_mul,ENNReal.ofReal_ofNat] at hn
    rw [← ENNReal.rpow_natCast]
    refine (Eq.trans (eLpNorm_congr_norm_ae (.of_forall fun y => ?_)) hn).le
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖a (t₀,y)‖ ^ (4:ℝ)),← pow_mul,norm_pow]
    exact (Real.rpow_natCast _ 4).symm
  have ht := (h.fourth_rate hlt hd (u := (1,0)) fun z hz => (h.time z hz).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg two_pos.le (h.nonneg z hz)))).trans (mul_le_mul_right (le_self_add :
        eLpNorm d 2 μ₀ ≤ B) _)
  have hy (i : Fin 2) := (h.fourth_rate hlt he (u := (0,axis i)) fun z hz =>
    (h.space z hz (axis i)).trans (by
      rw [Sobolev.norm_axis,mul_one]
      exact mul_le_mul_of_nonneg_left (le_abs_self _)
        (mul_nonneg two_pos.le (h.nonneg z hz)))).trans (mul_le_mul_right (le_add_self :
          eLpNorm e 2 μ₀ ≤ B) _)
  have key := strip_coordinate hlt hv hK (fun t ht y hy => by rw [h₀ t ht y hy]; simp) hA ht hy
  have hl : eLpNorm (fun z => (a z ^ 2) ^ 2) (3/2) μ₀ = x ^ 4 := by
    have hn := eLpNorm_norm_rpow (p := 3/2) (μ := μ₀) a (q := 4) (by norm_num)
    rw [show (3/2 : ℝ≥0∞) * ENNReal.ofReal 4 = 6 by
      rw [ENNReal.ofReal_ofNat,← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num] at hn
    rw [← ENNReal.rpow_natCast]
    refine Eq.trans (eLpNorm_congr_norm_ae (.of_forall fun z => ?_)) hn
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖a z‖ ^ (4:ℝ)),← pow_mul,norm_pow]
    exact (Real.rpow_natCast _ 4).symm
  rw [hl] at key
  rcases le_or_gt x A with hle | hgt
  · exact hle.trans le_self_add
  have hx₀ : x ≠ 0 := (zero_le.trans_lt hgt).ne'
  have hp : x ^ 3 * x ≤ x ^ 3 * (A + 4 * B) := by
    calc
      _ = x ^ 4 := (pow_succ x 3).symm
      _ ≤ A ^ 4 + 4 * x ^ 3 * B := key
      _ ≤ x ^ 3 * A + 4 * x ^ 3 * B := by
        gcongr
        rw [pow_succ]
        gcongr
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero 3 hx₀) (ENNReal.pow_ne_top hx)).mp hp

end StripMagnitude
end Curvature.Optical.ShortNull
