import Curvature.LowReference.Forcing.Quantities

/-!
# The dual norms of the quadratic arrays in the labels

For Lemma `st:fd180-2:uniform`. A test array on a leaf of the slab is a compact smooth test with
finitely many components in the labels, and its energy is the square of the gradient size. So the
dual norms in (B9) and (B10) are at most the ones on the framed product. The opposite inequality is
used in the forcing lemma, hence they are equal.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Slab

open Bel (ChartPoint)
open Optical.Lapse
open Recovery.ArrayDual
open Recovery.ForcingClasses (crossArray nullArray)

local notation "S₃" => 𝓘(ℝ,Harmonic.X)

universe u
variable (S : Slab.{u}) (Ψ : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {ι : Type*} [Fintype ι]

/-- A test array in the labels as a test with finitely many components. -/
def labelledTest {ψ : ι → Harmonic.X → ℝ} (h : LabelTest ψ) :
    Sobolev.Homogeneous.Test (EuclideanSpace ℝ ι) where
  toFun x := WithLp.toLp 2 fun a => ψ a x
  contDiff' := (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun a => (h a).1)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun a => (h a).2.isCompact) fun x hx => ?_
    by_contra hn
    refine hx (PiLp.ext fun a => ?_)
    have ha : x ∉ tsupport (ψ a) := fun ha => hn (mem_iUnion.mpr ⟨a,ha⟩)
    exact (image_eq_zero_of_notMem_tsupport ha : ψ a x = 0)
  tsupport_subset' := subset_univ _

/-- The gradient size of a test array in the labels is at most one if its energy is. -/
theorem labelledTest_size {ψ : ι → Harmonic.X → ℝ} (h : LabelTest ψ) (t : S.J)
    (he : labelEnergy (S.framed Ψ) t ψ ≤ 1) :
    (S.framed Ψ).testSize t (labelledTest h) ≤ 1 := by
  have H := (S.framed Ψ).metricFamily
  have ht : t.val ∈ Icc 0 S.τ := t.property
  have hv := H.leafVolume_eq ht
  let ℓ : ι → Harmonic.X → ℝ := fun a x =>
    Restart.Completed.length ((S.framed Ψ).g (t,x)) (fderiv ℝ (ψ a) x)
  have hi (a : ι) : Integrable (fun x => ℓ a x ^ 2) ((S.framed Ψ).leaf t) := by
    let φ : Sobolev.Homogeneous.Test ℝ := ⟨ψ a,(h a).1,(h a).2,subset_univ _⟩
    have hm := (length_memLp (H.leafAt ht) φ).integrable_sq
    rw [H.leafAt_metric ht,hv] at hm
    exact hm
  have hs (a : ι) (x : Harmonic.X) : Green.covectorLength ((S.framed Ψ).leafMetric t)
      (mvfderiv S₃ (ψ a)) x = ℓ a x :=
    (S.covectorLength_label Ψ t (h a).1 x).trans ((S.framed Ψ).length_slice
      (f := fun z => ψ a z.2) ((h a).1.comp contDiff_snd).contDiffOn ht x).symm
  have hd (a : ι) (x : Harmonic.X) : fderiv ℝ (fun y => labelledTest h y a) x = fderiv ℝ (ψ a) x :=
    rfl
  have hE : labelEnergy (S.framed Ψ) t ψ = ∫ x, ∑ a, ℓ a x ^ 2 ∂(S.framed Ψ).leaf t := by
    rw [integral_finsetSum _ fun a _ => hi a]
    exact Finset.sum_congr rfl fun a _ => integral_congr_ae (.of_forall fun x =>
      congrArg (· ^ 2) (hs a x))
  have hn (x : Harmonic.X) : 0 ≤ ∑ a, ℓ a x ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [one_pow,Fields.testSize,TransportCap.square_norm]
  calc ∫⁻ x, ‖√(∑ a, Restart.Completed.length ((S.framed Ψ).g (t,x))
        (fderiv ℝ (fun y => labelledTest h y a) x) ^ 2)‖ₑ ^ 2 ∂(S.framed Ψ).leaf t
      = ∫⁻ x, ENNReal.ofReal (∑ a, ℓ a x ^ 2) ∂(S.framed Ψ).leaf t := by
        refine lintegral_congr fun x => ?_
        simp only [hd]
        rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _),← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (hn x)]
    _ = ENNReal.ofReal (labelEnergy (S.framed Ψ) t ψ) := by
        rw [hE,ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun a _ => hi a)
          (.of_forall hn)]
    _ ≤ 1 := ENNReal.ofReal_le_one.mpr he

/-- The dual norm of the slab is at most the one on the product. -/
theorem dual_le_framed {Z : ι → S.M → ℝ} {Q : ι → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ slab S.τ, Q a z = Z a (S.coords Ψ z)) (t : S.J) :
    S.dual Z t ≤ (S.framed Ψ).arrayDual t Q := by
  rw [S.dual_labels Ψ Z t]
  refine iSup_le fun ψ => iSup₂_le fun hψ he => ?_
  refine le_iSup₂_of_le (labelledTest hψ) (S.labelledTest_size Ψ hψ t he) (le_of_eq ?_)
  refine congrArg (fun r : ℝ => ENNReal.ofReal |r|) (integral_congr_ae (.of_forall fun x => ?_))
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (· * ψ a x) (h a (t,x) ⟨t.property,mem_univ x⟩).symm

/-- The dual norms on the leaves agree. -/
theorem framed_dual_eq {Z : ι → S.M → ℝ} {Q : ι → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ slab S.τ, Q a z = Z a (S.coords Ψ z)) (t : S.J) :
    (S.framed Ψ).arrayDual t Q = S.dual Z t :=
  le_antisymm (S.framed_dual Ψ h t) (S.dual_le_framed Ψ h t)

/-- The square integrals in time of the dual norms agree. -/
theorem framed_dualNorm_eq {Z : ι → S.M → ℝ} {Q : ι → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ slab S.τ, Q a z = Z a (S.coords Ψ z)) :
    S.dualNorm Z S.τ =
      eLpNorm (fun t => (S.framed Ψ).arrayDual t Q) 2 (volume.restrict (Icc 0 S.τ)) := by
  rw [dualNorm,restrict_Ioo_eq_restrict_Icc]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [S.dualAt_eq Z ⟨t,ht⟩]
  exact (S.framed_dual_eq Ψ h ⟨t,ht⟩).symm

/-- The norm (B9) on the product. -/
theorem null_dual_eq : S.dualNorm S.nullA S.τ =
    eLpNorm (fun t => (S.framed Ψ).arrayDual t (nullArray (S.framed Ψ))) 2
      (volume.restrict (Icc 0 S.τ)) :=
  S.framed_dualNorm_eq Ψ fun a _ hz => congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (S.framed_dA Ψ a.2.1 a.1.1 hz) (S.framed_dA Ψ a.2.2 a.1.2 hz))
    (congrArg₂ (· * ·) (S.framed_dA Ψ a.2.1 a.1.2 hz) (S.framed_dA Ψ a.2.2 a.1.1 hz))

/-- The norm (B10) on the product. -/
theorem cross_dual_eq : S.dualNorm S.crossA S.τ =
    eLpNorm (fun t => (S.framed Ψ).arrayDual t (crossArray (S.framed Ψ))) 2
      (volume.restrict (Icc 0 S.τ)) :=
  S.framed_dualNorm_eq Ψ fun a _ hz => Finset.sum_congr rfl fun l _ =>
    congrArg₂ (· * ·) (S.framed_dA Ψ (l,a.2.1) a.1.1 hz) (S.framed_dA Ψ (a.1.2,a.2.2) l hz)

end Curvature.Strategy.Slab
