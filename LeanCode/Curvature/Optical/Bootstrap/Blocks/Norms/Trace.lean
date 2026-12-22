import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Bootstrap.Fourier
import Curvature.Optical.Massive.EnergyProduct.Bulk
import Curvature.Optical.Massive.Products.Heat

/-!
# Literal and essential Fourier suprema on a face

Step 1 of `st:fd112-2:blocks`. Use the given continuous L² path
at both caps. Positivity of the duration is needed for the equality
of suprema. Only the upper bound on the duration is needed for the
comparison with the bulk time norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Blocks

open Sharp (X Cutoff time realProject)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class)
open Heat (Profiles)
open Heat.Parameter (Time Lists completed)
open Hodge (intervalMeasure interval_mass)
open Massive (Admissible Xq Xq_eq realX T T_two T_sup T_mono)
open Massive.EnergyProduct (restrict)
open Fourier.ProductL2 (slice slice_of_ae)

variable {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : PlaneEvent → E} {u : Time s → L2Class 2 E}

theorem admissible (hf : ContinuousOn f (Planar.strip s))
    (he : ∀ t : Time s, ⇑(u t) =ᵐ[volume] fun x => f (t,x)) :
    Admissible .sup (restrict s f) u := by
  have hc : Continuous (restrict s f) :=
    hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property,trivial⟩)
  exact ⟨hc.aestronglyMeasurable,by simp,fun _ => he⟩

theorem time_le_sup (hs : s ≤ 1) (a : Time s → ℝ≥0∞) : T .two a ≤ T .sup a := by
  have hm : intervalMeasure s univ ≤ 1 := by
    rw [interval_mass,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hs
  refine (T_mono .two (g := fun _ => ⨆ t, a t) (.of_forall fun t => le_iSup a t)).trans ?_
  rw [T_two,T_sup,eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,enorm_eq_self]
  exact mul_le_of_le_one_right' (ENNReal.rpow_le_one hm (by positivity))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : Cutoff)

theorem two_le_sup {g : Time s × X → E} (hs : s ≤ 1) (h : Admissible .sup g u) :
    Xq C .two g ≤ Xq C .sup g := by
  have ha : Admissible .two g u := ⟨h.joint,fun _ => h.eq_ae,by simp⟩
  rw [Xq_eq C ha,Xq_eq C h]
  exact ENNReal.tsum_le_tsum fun _ => time_le_sup hs _

theorem literal (hs : 0 < s) (hu : Continuous u)
    (he : ∀ t : Time s, ⇑(u t) =ᵐ[volume] fun x => f (t,x)) (j : ℕ) :
    (⨆ t, ‖realProject C j (u t)‖ₑ) =
      eLpNorm (fun t => realProject C j (slice volume f t)) ⊤ (time s) := by
  have hv (t : Time s) : slice volume f t = u t := slice_of_ae (he t).symm
  have hc : ContinuousOn (slice volume f) (Icc 0 s) :=
    continuousOn_iff_continuous_restrict.mpr (hu.congr fun t => (hv t).symm)
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [← hv t]
    exact at_time C hs hc EventuallyEq.rfl t.property j
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (congrArg (fun v => ‖realProject C j v‖ₑ) (hv ⟨t,ht⟩)).trans_le
    (le_iSup (fun r => ‖realProject C j (u r)‖ₑ) ⟨t,ht⟩)

theorem literal_eq (hs : 0 < s) (hf : ContinuousOn f (Planar.strip s)) (hu : Continuous u)
    (he : ∀ t : Time s, ⇑(u t) =ᵐ[volume] fun x => f (t,x)) :
    Xq C .sup (restrict s f) = Planar.Bands.realFourier C ⊤ s f := by
  rw [Xq_eq C (admissible hf he)]
  exact tsum_congr (literal C hs hu he)

variable {C} {K₀ h η : ℝ} {p : Profiles} (A : SmallFace C p K₀ h η s)

theorem besov_le (he : ∀ t : Time s, ⇑(u t) =ᵐ[volume] fun x => f (t,x)) :
    A.besov f ≤ ENNReal.ofReal (Massive.Arrays.bulkCost (1/2)) *
      ⨆ t, realSize (1/2) (u t) := by
  apply uniform C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [slice_of_ae (he ⟨t,ht⟩).symm]
  exact le_iSup (fun r => realSize (1/2) (u r)) ⟨t,ht⟩

theorem bulk_le_besov (hf : ContinuousOn f (Planar.strip s)) (hu : Continuous u)
    (he : ∀ t : Time s, ⇑(u t) =ᵐ[volume] fun x => f (t,x)) :
    Xq C .two (restrict s f) ≤ A.besov f :=
  (two_le_sup C A.family.time.2 (admissible hf he)).trans_eq (literal_eq C A.duration hf hu he)

variable {r : ℕ} {a : PlaneEvent → ListSpace r} {v : Time s → Lists r}

theorem B0_eq (ha : ContinuousOn a (Planar.strip s))
    (he : ∀ t : Time s, ⇑(v t) =ᵐ[volume] fun x => a (t,x)) :
    A.comparison.B0 p (restrict s a) = A.family.Yq p .sup v :=
  (A.all_times (admissible ha he)).symm.trans (A.family.Y_eq p (admissible ha he))

theorem face_comparison (ha : ContinuousOn a (Planar.strip s)) (hv : Continuous v)
    (he : ∀ t : Time s, ⇑(v t) =ᵐ[volume] fun x => a (t,x)) :
    let k := ENNReal.ofReal (Massive.heatCost (massiveCost K₀) r p)
    k⁻¹ * A.besov a ≤ A.comparison.B0 p (restrict s a) ∧
    A.comparison.B0 p (restrict s a) ≤ k * A.besov a ∧
    Xq C .two (restrict s a) ≤ A.besov a := by
  obtain ⟨_,hl,hr⟩ := A.massive.heat_B0 A.small p C (admissible ha he)
  rw [literal_eq C A.duration ha hv he] at hl hr
  exact ⟨hl,hr,bulk_le_besov A ha hv he⟩

theorem finite (ha : ContinuousOn a (Planar.strip s)) (hv : Continuous v)
    (he : ∀ t : Time s, ⇑(v t) =ᵐ[volume] fun x => a (t,x))
    (hh : (⨆ t, realSize (1/2) (v t)) < ⊤) :
    A.besov a < ⊤ ∧ A.comparison.B0 p (restrict s a) < ⊤ ∧ Xq C .two (restrict s a) < ⊤ := by
  have hb := (besov_le A he).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh)
  obtain ⟨_,hr,ht⟩ := face_comparison A ha hv he
  exact ⟨hb,hr.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb),ht.trans_lt hb⟩

end Curvature.Optical.Bootstrap.Blocks
