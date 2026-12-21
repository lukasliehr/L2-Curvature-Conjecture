import Curvature.Regional.Estimate.Constants
import Curvature.Regional.Estimate.Total

/-!
# The regional trilinear estimate

Part 18, Lemma 120.14 (`st:global-maximal:regional-estimate`). Fix
one reference development, its frame, all its representations and
the compact region D. The absolute-value estimate on subsets retains
the same two sizes on D. The proof already works for a continuous
Weyl field on D, including either time face.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration
open Extension.Classical (Choices Setup ReferenceData)
open Angular (Sphere)
local notation "A" => 𝓡∂ 4

variable {terminal : Bool} {c : Choices} {s : Setup c} {d : ReferenceData s} {C η : ℝ}
    (Z : ReferenceSlab d terminal C η)

def bound (W : Field Z.R 4) (D : Set Z.R.M) : ℝ :=
  trConstant C * η * (bulk Z.R W D).toReal * (flux Z.phases W D).toReal +
    trConstant C * η^2 * (energy Z.R W D).toReal^2

structure Estimate (W : Field Z.R 4) (D : Set Z.R.M) : Prop where
  mem : MemLp (length Z.R W) 2 (Z.R.dV.restrict D)
  bulk_le_energy : bulk Z.R W D ≤ energy Z.R W D
  integrable : IntegrableOn (contraction Z.R W) D Z.R.dV
  integral : |∫ p in D, contraction Z.R W p ∂Z.R.dV| ≤ bound Z W D
  subset : ∀ B ⊆ D, MeasurableSet B →
    (∫ p in B, |contraction Z.R W p| ∂Z.R.dV) ≤ bound Z W D
  mask : ∀ (a i : Spatial) (γ : (Z.representation a i).sources.Γ) (θ : Sphere) (v : ℝ),
    masked (Z.representation a i).sources W D γ θ v ≤
      faceNorm ((Z.representation a i).sources.phase γ) W D θ v

variable {D : Set Z.R.M} {W : Field Z.R 4}

theorem estimate_of_continuous (hd : IsCompact D) (hw : ContinuousFieldOn Z.R W D)
    (hW : ∀ p ∈ D, Weyl Z.R p (W p)) (hfin : energy Z.R W D + flux Z.phases W D < ⊤) :
    Estimate Z W D := by
  obtain ⟨he,hf⟩ := ENNReal.add_lt_top.mp hfin
  have hb := bulk_le hw hd.measurableSet
  have hm := hb.trans_lt he
  have hh : eLpNorm (contraction Z.R W) 1 (Z.R.dV.restrict D) ≤ ENNReal.ofReal (bound Z W D) :=
    (total_bound Z hw hd hW).trans (numerical Z.bounds.constant Z.bounds.size.1 he hf hm)
  rw [eLpNorm_one_eq_lintegral_enorm] at hh
  have hn : 0 ≤ bound Z W D := by
    have := trConstant_nonneg Z.bounds.constant
    have := Z.bounds.size.1
    unfold bound
    positivity
  refine ⟨⟨hw.norm.aestronglyMeasurable hd.measurableSet,hm⟩,hb,
    ⟨(continuous_contraction hw).aestronglyMeasurable hd.measurableSet,
      hh.trans_lt ENNReal.ofReal_lt_top⟩,?_,?_,fun a i γ θ v =>
      masked_le (Z.representation a i).sources W D γ θ v⟩
  · rw [← Real.norm_eq_abs,← ENNReal.ofReal_le_ofReal_iff hn,ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm _).trans hh
  · intro B hB _
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,← ENNReal.ofReal_le_ofReal_iff hn,ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [Real.enorm_eq_ofReal_abs,abs_abs]
    simp only [Real.enorm_eq_ofReal_abs] at hh
    exact (lintegral_mono_set hB).trans hh

theorem regional_estimate (hd : IsCompact D)
    {O : Set Z.R.M} (hs : closure D ⊆ O)
    {b : Basis Slot ℝ (EuclideanSpace ℝ Slot)} (hw : Cartan.TensorSmoothOn A b W O)
    (hW : ∀ p ∈ D, Weyl Z.R p (W p)) (hfin : energy Z.R W D + flux Z.phases W D < ⊤) :
    Estimate Z W D :=
  estimate_of_continuous Z hd (continuous_of_smooth hw (subset_closure.trans hs)) hW hfin

theorem curvature_estimate (hd : IsCompact D) :
    Estimate Z (Z.R.C.metric.jetTensor 0) D :=
  estimate_of_continuous Z hd (curvature_continuous Z.R D) (fun p _ => curvature_weyl Z.R p)
    ((curvature_bound Z D).trans_lt ENNReal.ofReal_lt_top)

end Curvature.Regional
