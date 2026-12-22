import Curvature.Measure.CoordinateDensity.Scalar
import Curvature.Optical.ShortNull.Half.Norm
import Curvature.Sharp.Interpolation

/-!
# Fourier and intrinsic half norms in one chart

For `st:short-null:setting` (3) and `st:short-null:half`. The identity
on scalar functions maps the two endpoint pairs to each other with cost
`√c` on the pivot spaces and `c` on the form domains. Interpolation gives
the constant `c` in both directions, hence equality on the Euclidean
plane, where the constant is one.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat Heat.PlaneScalar Curvature.Interpolation
open Heat.Plane (Comparable X)
open Sobolev (L2Class Hs)
open Sharp (hSize)
open Sharp.Interpolation (complexPair complex_size_sq complex_total)

variable {𝕂 : Type*} [RCLike 𝕂]

open Classical in
/-- The extended Fourier half norm on the Euclidean plane, infinite off `L²`. -/
def flatHalf (f : X → 𝕂) : ℝ≥0∞ :=
  if h : MemLp (complexify f) 2 volume then
    hSize (1/2) (𝓕 (h.toLp _) : L2Class 2 ℂ) else ⊤

theorem flatHalf_of_memLp {f : X → 𝕂} (h : MemLp (complexify f) 2 volume) :
    flatHalf f = hSize (1/2) (𝓕 (h.toLp _) : L2Class 2 ℂ) := dif_pos h

theorem flatHalf_top {f : X → 𝕂} (h : ¬MemLp f 2 volume) : flatHalf f = ⊤ :=
  dif_neg (mt memLp_complexify.mp h)

theorem flatHalf_congr {f g : X → 𝕂} (h : f =ᵐ[volume] g) : flatHalf f = flatHalf g := by
  have he : complexify f =ᵐ[volume] complexify g :=
    h.mono fun x hx => congrArg (RCLike.map 𝕂 ℂ) hx
  by_cases hf : MemLp (complexify f) 2 volume
  · rw [flatHalf_of_memLp hf,flatHalf_of_memLp ((memLp_congr_ae he).mp hf),
      MemLp.toLp_congr hf ((memLp_congr_ae he).mp hf) he]
  · rw [flatHalf,flatHalf,dif_neg hf,dif_neg (mt (memLp_congr_ae he).mpr hf)]

theorem flatHalf_class (u : L2Class 2 ℂ) : flatHalf ⇑u = hSize (1/2) (𝓕 u : L2Class 2 ℂ) := by
  have h : MemLp (complexify ⇑u) 2 volume := by rw [complexify_complex]; exact Lp.memLp u
  have he : h.toLp _ = u := Lp.ext (h.coeFn_toLp.trans (.of_eq (complexify_complex _)))
  rw [flatHalf_of_memLp h,he]

private theorem half_mem : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num

/-- On the Fourier space of order one half this is its Hilbert norm. -/
theorem flatHalf_physical (v : Hs (1/2) 2 ℂ) :
    flatHalf ⇑(Hs.physical (by norm_num : (0:ℝ) ≤ 1/2) v) = ‖v‖ₑ := by
  rw [flatHalf_class,Sharp.hSize_congr _ (Hs.fourier_physical _ v),Sharp.hSize_frequency]

theorem flatHalf_finite {f : X → 𝕂} : flatHalf f < ⊤ ↔
    ∃ v : Hs (1/2) 2 ℂ, ⇑(Hs.physical (by norm_num : (0:ℝ) ≤ 1/2) v) =ᵐ[volume] complexify f := by
  constructor
  · intro hf
    have h : MemLp (complexify f) 2 volume := by
      by_contra hn
      exact hf.ne (dif_neg hn)
    rw [flatHalf_of_memLp h] at hf
    obtain ⟨v,hv⟩ := (Hs.mem_range_physical_iff (by norm_num : (0:ℝ) ≤ 1/2) (h.toLp _)).mpr
      ⟨Sobolev.weighted_measurable _ (Lp.aestronglyMeasurable _),hf⟩
    exact ⟨v,by rw [hv]; exact h.coeFn_toLp⟩
  · rintro ⟨v,hv⟩
    have h : MemLp (complexify f) 2 volume := (memLp_congr_ae hv).mp (Lp.memLp _)
    have he : h.toLp _ = Hs.physical (by norm_num : (0:ℝ) ≤ 1/2) v :=
      Lp.ext (h.coeFn_toLp.trans hv.symm)
    rw [flatHalf_of_memLp h,he,← flatHalf_class,flatHalf_physical]
    exact enorm_lt_top

section Compare
variable {c : ℝ} (P : Comparable c)

theorem area_le : P.μ ≤ ENNReal.ofReal c • volume := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (P.density x).2)

theorem volume_le : volume ≤ ENNReal.ofReal c • P.μ := by
  rw [Comparable.μ,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure X))]
  refine withDensity_mono (.of_forall fun x => ?_)
  rw [Pi.one_apply,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul P.pos.le,ENNReal.one_le_ofReal]
  exact (inv_le_iff_one_le_mul₀' P.pos).mp (P.density x).1

/-- Comparison of all Lebesgue norms for the area and for Lebesgue measure. -/
theorem eLpNorm_area {G : Type*} [NormedAddCommGroup G] (f : X → G) (p : ℝ≥0∞) :
    eLpNorm f p P.μ ≤ ENNReal.ofReal (c ^ (p.toReal)⁻¹) * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ ENNReal.ofReal (c ^ (p.toReal)⁻¹) * eLpNorm f p P.μ :=
  ⟨CoordinateDensity.eLpNorm_le_of_measure_le P.pos (area_le P) f p,
    CoordinateDensity.eLpNorm_le_of_measure_le P.pos (volume_le P) f p⟩

theorem memLp_area {G : Type*} [NormedAddCommGroup G] {f : X → G} {p : ℝ≥0∞} :
    MemLp f p P.μ ↔ MemLp f p volume := by
  constructor
  · exact fun h => ⟨h.1.mono_ac P.volume_ac,(eLpNorm_area P f p).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩
  · exact fun h => ⟨h.1.mono_ac (withDensity_absolutelyContinuous _ _),
      (eLpNorm_area P f p).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩

private theorem root_two : c ^ ((2:ℝ≥0∞).toReal)⁻¹ = √c := by
  rw [ENNReal.toReal_ofNat,Real.sqrt_eq_rpow,one_div]

private theorem root_le (h : 1 ≤ c) : √c ≤ c := Real.sqrt_le_self_iff.mpr (Or.inr h)

/-- Endpoint bounds from the metric pair to the Euclidean pair. -/
theorem transfers_flat {x : Lp ℂ 2 P.μ} {y : L2Class 2 ℂ} (h : ⇑x =ᵐ[volume] y) :
    Pair.Transfers (form P).pair (complexPair ℂ) (√c) c x y := by
  intro u v he
  have hu := (memLp_area P).mp (Lp.memLp u)
  refine ⟨hu.toLp _,chartEquiv P v,?_,?_,chartEquiv_bound P v⟩
  · refine Lp.ext (Filter.EventuallyEq.trans (Lp.coeFn_add (hu.toLp _) (value P v)) ?_)
    have he' : u + (form P).iota v = x := he
    have ha := P.ae_iff.mp (Lp.coeFn_add u ((form P).iota v))
    rw [he'] at ha
    filter_upwards [hu.coeFn_toLp,form_value P v,h,ha] with z h₁ h₂ h₃ h₄
    rw [Pi.add_apply,h₁,← h₂,← h₃,h₄,Pi.add_apply]
  · have hh := (eLpNorm_area P u 2).2
    rw [root_two] at hh
    rw [Lp.norm_toLp,Lp.norm_def,← ENNReal.toReal_ofReal (Real.sqrt_nonneg c),← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hh

/-- Endpoint bounds from the Euclidean pair to the metric pair. -/
theorem transfers_area {x : Lp ℂ 2 P.μ} {y : L2Class 2 ℂ} (h : ⇑x =ᵐ[volume] y) :
    Pair.Transfers (complexPair ℂ) (form P).pair (√c) c y x := by
  intro u v he
  have hu := (memLp_area P).mpr (Lp.memLp u)
  refine ⟨hu.toLp _,(chartEquiv P).symm v,?_,?_,chartEquiv_symm_bound P v⟩
  · refine Lp.ext (Filter.EventuallyEq.trans
      (Lp.coeFn_add (hu.toLp _) ((form P).iota ((chartEquiv P).symm v))) (P.ae_iff.mpr ?_))
    have he' : u + Hs.physical zero_le_one v = y := he
    have ha := Lp.coeFn_add u (Hs.physical zero_le_one v)
    rw [he'] at ha
    have hv : value P ((chartEquiv P).symm v) = Hs.physical zero_le_one v :=
      congrArg (Hs.physical zero_le_one) ((chartEquiv P).apply_symm_apply v)
    filter_upwards [P.ae_iff.mp hu.coeFn_toLp,form_value P ((chartEquiv P).symm v),h,ha]
      with z h₁ h₂ h₃ h₄
    rw [Pi.add_apply,h₁,h₂,h₃,h₄,Pi.add_apply,hv]
  · have hh := (eLpNorm_area P u 2).1
    rw [root_two] at hh
    rw [Lp.norm_toLp,Lp.norm_def,← ENNReal.toReal_ofReal (Real.sqrt_nonneg c),← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hh

/-- The Fourier norm costs at most `c` times the intrinsic norm, for every scalar function. -/
theorem flatHalf_le (f : X → 𝕂) : flatHalf f ≤ ENNReal.ofReal c * half P f := by
  by_cases hf : MemLp (complexify f) 2 P.μ
  · have hv := (memLp_area P).mp hf
    have he : ⇑(hf.toLp _) =ᵐ[volume] complexify f := P.ae_iff.mp hf.coeFn_toLp
    have hh := (transfers_flat P (he.trans hv.coeFn_toLp.symm)).size_max
        ((form P).mem_pair _) (Real.sqrt_nonneg c) (1/2)
    rw [max_eq_right (root_le P.one_le)] at hh
    rw [flatHalf_of_memLp hv,half_of_memLp P hf]
    exact cancel (complex_size_sq half_mem _) (pair_size (form P) _) hh
  · rw [half,dif_neg hf,ENNReal.mul_top (ENNReal.ofReal_pos.mpr P.pos).ne']
    exact le_top

/-- The intrinsic norm costs at most `c` times the Fourier norm, for every scalar function. -/
theorem half_le (f : X → 𝕂) : half P f ≤ ENNReal.ofReal c * flatHalf f := by
  by_cases hv : MemLp (complexify f) 2 volume
  · have hf := (memLp_area P).mpr hv
    have he : ⇑(hf.toLp _) =ᵐ[volume] complexify f := P.ae_iff.mp hf.coeFn_toLp
    have hh := (transfers_area P (he.trans hv.coeFn_toLp.symm)).size_max
        (complex_total _) (Real.sqrt_nonneg c) (1/2)
    rw [max_eq_right (root_le P.one_le)] at hh
    rw [flatHalf_of_memLp hv,half_of_memLp P hf]
    exact cancel (pair_size (form P) _) (complex_size_sq half_mem _) hh
  · rw [flatHalf,dif_neg hv,ENNReal.mul_top (ENNReal.ofReal_pos.mpr P.pos).ne']
    exact le_top

theorem half_lt_top_iff (f : X → 𝕂) : half P f < ⊤ ↔ flatHalf f < ⊤ :=
  ⟨fun h => (flatHalf_le P f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),
    fun h => (half_le P f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

/-- With comparison constant one, in particular on the identity plane, the
intrinsic half norm is the Fourier half norm. -/
theorem half_eq_flatHalf (P : Comparable 1) (f : X → 𝕂) : half P f = flatHalf f := by
  apply le_antisymm
  · simpa using half_le P f
  · simpa using flatHalf_le P f

end Compare

/-- The Euclidean plane. -/
def euclideanPlane : Comparable 1 where
  one_le := le_rfl
  g _ := innerSL ℝ
  smooth := contDiff_const
  symm _ v w := by rw [innerSL_apply_apply,innerSL_apply_apply,real_inner_comm]
  bounds _ v := by
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq]
    simp

end Curvature.Optical.ShortNull
