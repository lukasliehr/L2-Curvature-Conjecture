import Curvature.Optical.PlaneEnergy.First
import Curvature.Optical.ShortNull.Sobolev.SlabSix
import Curvature.Optical.ShortNull.Sobolev.StripCutoff

/-!
# The sixth power on a transported plane from the first screen energy

For `st:fd147-3:magnitudes`. The length of a smooth screen tensor of any rank on the closed slab
satisfies the hypotheses of the Euclidean strip lemma, with the derivative lengths `|D_LF|` and
`√K|∇F|`. So the norms in `L²`, `L⁴` and `L⁶` of the bulk measure and the norms in `L⁴` of all
sections are bounded by the first energy. The constant depends only on the comparison of the section
metrics, and no derivative of the metric or of the area density enters.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Aggregation.PrefixData

open Optical
open Sharp (X slab xt)
open Sharp.Frame (SlabField Smooth)
open Planar (Base strip)

section Plane
variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {F : SlabField 0 r}

/-- The length of a smooth screen tensor in the form of the strip lemma. -/
theorem plane_magnitude (hf : Smooth s F) : ShortNull.StripMagnitude 0 s (H.length F)
    (H.length (H.DL F)) (fun z => √K * H.length (H.gradient F) z) where
  nonneg _ _ := Real.sqrt_nonneg _
  smooth := by
    have h := (H.pairing hf).smooth
    simp only [H.list_norm] at h
    exact h
  time z hz := by
    have h := (H.pairing hf).rule z hz (1,0)
    simp only [H.list_norm] at h
    refine (congrArg abs h).trans_le ?_
    rw [abs_mul,abs_two,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
    rw [mul_comm,H.list_norm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (H.weighted.temporal_le (D := H.listDerivative F) hz).trans_eq
      (congrFun (H.temporal_list F) z)
  space z hz v := by
    have h := (H.pairing hf).rule z hz (0,v)
    simp only [H.list_norm] at h
    refine (congrArg abs h).trans_le ?_
    have hs := H.weighted.sections.spatial_le (A := K) hz (H.listDerivative F)
      (fun w => ((H.P z.1).bounds z.2 w).2) v
    rw [congrFun (H.spatial_list F) z] at hs
    rw [abs_mul,abs_two]
    refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) zero_le_two).trans_eq ?_
    rw [H.list_norm]
    ring

/-- The constant of the sixth power, depending only on the metric comparison. -/
def sixCost (K : ℝ) : ℝ := 16 * K^3

theorem plane_six (hf : Smooth s F) : H.bulk F 6 ≤ ENNReal.ofReal (sixCost K) * H.E F := by
  have hK := (H.P 0).one_le
  have h₀ : 0 < K := zero_lt_one.trans_le hK
  by_cases he : H.E F = ⊤
  · rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by unfold sixCost; positivity)).ne']
    exact le_top
  have hE : H.E F = H.bulk F 2 + H.bulk (H.gradient F) 2 + H.bulk (H.DL F) 2 +
      H.cap F 2 + H.cap F 4 := rfl
  have h₂ : H.bulk F 2 ≤ H.E F := by
    rw [hE]
    simp only [add_assoc]
    exact le_self_add
  have hfin : eLpNorm (H.length F) 2 (volume.restrict (ShortNull.Strip 0 s)) < ⊤ := by
    have h := (H.weighted.bulk_norm (H.length F) one_le_two).2
    rw [WeightedSlab.slab_eq] at h
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (h₂.trans_lt (lt_top_iff_ne_top.mpr he)))
  have h := (plane_magnitude H hf).six H.time.1 hfin
  have hc : eLpNorm (fun y => H.length F (0,y)) 4 volume ≤ ENNReal.ofReal K * H.cap F 4 :=
    (H.weighted.area_norm 0 _ (by norm_num)).2
  have ht : eLpNorm (H.length (H.DL F)) 2 (volume.restrict (ShortNull.Strip 0 s)) ≤
      ENNReal.ofReal (2*K) * H.bulk (H.DL F) 2 := by
    have h := (H.weighted.bulk_norm (H.length (H.DL F)) one_le_two).2
    rwa [WeightedSlab.slab_eq] at h
  have hy : eLpNorm (fun z => √K * H.length (H.gradient F) z) 2
      (volume.restrict (ShortNull.Strip 0 s)) ≤
        ENNReal.ofReal K * (ENNReal.ofReal (2*K) * H.bulk (H.gradient F) 2) := by
    have h := (H.weighted.bulk_norm (H.length (H.gradient F)) one_le_two).2
    rw [WeightedSlab.slab_eq] at h
    refine (eLpNorm_const_smul_le (c := √K) (f := H.length (H.gradient F))).trans
      (mul_le_mul' ?_ h)
    rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨h₀.le,by nlinarith⟩)
  have hb := (H.weighted.bulk_norm (H.length F) (p := 6) (by norm_num)).1
  rw [WeightedSlab.slab_eq] at hb
  have c₁ : ENNReal.ofReal K ≤ ENNReal.ofReal (8*K^2) := ENNReal.ofReal_le_ofReal (by nlinarith)
  have c₂ : 4 * ENNReal.ofReal (2*K) ≤ ENNReal.ofReal (8*K^2) := by
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have c₃ : 4 * (ENNReal.ofReal K * ENNReal.ofReal (2*K)) ≤ ENNReal.ofReal (8*K^2) := by
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul h₀.le,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hs : eLpNorm (H.length F) 6 (volume.restrict (ShortNull.Strip 0 s)) ≤
      ENNReal.ofReal (8*K^2) * H.E F := by
    refine h.trans ((add_le_add hc (mul_le_mul_right (add_le_add ht hy) 4)).trans ?_)
    calc
      _ = ENNReal.ofReal K * H.cap F 4 + 4 * ENNReal.ofReal (2*K) * H.bulk (H.DL F) 2 +
          4 * (ENNReal.ofReal K * ENNReal.ofReal (2*K)) * H.bulk (H.gradient F) 2 := by ring
      _ ≤ ENNReal.ofReal (8*K^2) * H.cap F 4 + ENNReal.ofReal (8*K^2) * H.bulk (H.DL F) 2 +
          ENNReal.ofReal (8*K^2) * H.bulk (H.gradient F) 2 := by gcongr
      _ = ENNReal.ofReal (8*K^2) *
          (H.bulk (H.gradient F) 2 + H.bulk (H.DL F) 2 + H.cap F 4) := by ring
      _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [hE]
        refine add_le_add ?_ le_rfl
        refine le_trans ?_ le_self_add
        rw [add_assoc (H.bulk F 2)]
        exact le_add_self
  refine hb.trans ((mul_le_mul_right hs _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),sixCost]
  congr 2
  ring

/-- The bulk norms between the second and the sixth power. -/
theorem plane_bulk (hf : Smooth s F) {q : ℝ≥0∞} (hq : 2 ≤ q) (hq' : q ≤ 6) :
    H.bulk F q ≤ ENNReal.ofReal (1 + sixCost K) * H.E F := by
  have hK : 0 ≤ sixCost K := by
    have := zero_lt_one.trans_le (H.P 0).one_le
    unfold sixCost
    positivity
  have hm : AEStronglyMeasurable (H.length F) H.ν := by
    have h : AEStronglyMeasurable (H.length F) (slab s) := by
      rw [WeightedSlab.slab_eq]
      exact (H.length_continuous hf).aestronglyMeasurable (measurableSet_Icc.prod .univ)
    exact h.mono_ac ((withDensity_absolutelyContinuous _ _).trans
      (withDensity_absolutelyContinuous _ _))
  have h₂ : H.bulk F 2 ≤ H.E F := by
    change H.bulk F 2 ≤ H.bulk F 2 + H.bulk (H.gradient F) 2 + H.bulk (H.DL F) 2 +
      H.cap F 2 + H.cap F 4
    simp only [add_assoc]
    exact le_self_add
  refine (ShortNull.eLpNorm_between hm hq hq').trans ((add_le_add h₂ (plane_six H hf)).trans_eq ?_)
  rw [ENNReal.ofReal_add zero_le_one hK,ENNReal.ofReal_one]
  ring

/-- The norm in `L⁴` of every section, including both caps, with its own area. -/
theorem plane_section (hf : Smooth s F) {t : ℝ} (ht : t ∈ Icc 0 s) :
    eLpNorm (fun x => H.length F (t,x)) 4 (H.area t) ≤
      ENNReal.ofReal (K * PlaneEnergy.firstCost K) * H.E F := by
  have hK := zero_lt_one.trans_le (H.P 0).one_le
  have h := H.weighted.cap_le (H.length_continuous hf) (p := 4) (by norm_num) ht
  rw [H.xt_mixed hf] at h
  refine h.trans ((mul_le_mul_right (le_self_add.trans (H.first_four hf)) _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul hK.le]

end Plane

/-- One constant for the norms on the faces with metric comparison K. It is chosen before the plane,
its duration, the rank and the field. -/
theorem exists_plane_bounds {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {F : SlabField 0 r}, Smooth s F →
      (∀ q : ℝ≥0∞, 2 ≤ q → q ≤ 6 → H.bulk F q ≤ ENNReal.ofReal C * H.E F) ∧
      ∀ t ∈ Icc 0 s, eLpNorm (fun x => H.length F (t,x)) 4 (H.area t) ≤
        ENNReal.ofReal C * H.E F := by
  have h₀ : 0 < K := zero_lt_one.trans_le hK
  have h₁ : 0 < sixCost K := by
    unfold sixCost
    positivity
  have h₂ : 0 < K * PlaneEnergy.firstCost K := mul_pos h₀ (PlaneEnergy.firstCost_pos hK)
  refine ⟨1 + sixCost K + K * PlaneEnergy.firstCost K,by linarith,fun H _ _ hf =>
    ⟨fun q hq hq' => (plane_bulk H hf hq hq').trans ?_,
      fun t ht => (plane_section H hf ht).trans ?_⟩⟩
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end Curvature.Aggregation.PrefixData
