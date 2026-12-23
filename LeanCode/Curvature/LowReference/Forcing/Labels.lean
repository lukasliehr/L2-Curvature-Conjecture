import Curvature.Recovery.ArrayDual.Measures
import Curvature.Recovery.Entry.EnergySlice
import Curvature.Strategy.Selected.Dual

/-!
# The bulk norms and the dual norms of a slab in the labels

For `st:fd180-2:forcing`. The labels `(t,x) ↦ 𝒳(t,Ψ x)` carry `n dμ_t dt` to the spacetime measure
of the slab and the leaf measures to each other. So the norms in `L²(dV)` in (B5)-(B7) are the
norms of the arrays on the product. A compact smooth test on `ℝ³` with finitely many components is
a test array of the slab with the same gradient size, which bounds the dual norms on the product
by the ones in (B9) and (B10).
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Slab

open Bel (ChartPoint ChartSmooth ChartSpace)
open Optical Optical.Lapse
open Optical.Lapse.Framed (regular)
open Sobolev.Homogeneous (Test)
open TransportCap (square_norm)

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) (Ψ : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero)

/-- A smooth function of the slab is smooth on the product up to the caps. -/
theorem framed_smooth {φ : S.M → ℝ} (hφ : SmoothScalar A₄ φ) {f : ChartPoint → ℝ}
    (hf : ∀ y ∈ slab S.τ, f y = φ (S.coords Ψ y)) : ContDiffOn ℝ ∞ f (slab S.τ) :=
  (regular (Labels.scalar_smooth (S.coords_product Ψ) hφ)).congr hf

variable {ι : Type*} [Fintype ι]

theorem framed_len {U : ι → S.M → ℝ} {V : ι → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ slab S.τ, V a z = U a (S.coords Ψ z)) {z : ChartPoint} (hz : z ∈ slab S.τ) :
    Framed.len V z = S.len U (S.coords Ψ z) :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (h a z hz))

/-- The norm in `L²(dV)` on the product is the one of the slab. -/
theorem framed_bulk {U : ι → S.M → ℝ} (hU : ∀ a, SmoothScalar A₄ (U a))
    {V : ι → ChartPoint → ℝ} (h : ∀ a, ∀ z ∈ slab S.τ, V a z = U a (S.coords Ψ z)) :
    (S.framed Ψ).bulk V = S.total S.τ (S.len U) := by
  have hV (a : ι) : ContinuousOn (V a) (slab S.τ) :=
    (S.framed_smooth Ψ (hU a) (h a)).continuousOn
  have hn : Measurable ((slab S.τ).restrict (S.framed Ψ).n) :=
    (continuousOn_iff_continuous_restrict.mp (S.framed Ψ).lapse_smooth.continuousOn).measurable
  have hl : Measurable ((slab S.τ).restrict fun z => ‖Framed.len V z‖ₑ ^ 2) :=
    (Fields.len_measurable (.of_continuous hV)).enorm.pow_const 2
  have hc : Continuous (S.len U) := S.len_continuous fun a => (hU a).mdifferentiable.continuous
  suffices he : (S.framed Ψ).bulk V ^ 2 = S.total S.τ (S.len U) ^ 2 from
    le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp he.le)
      ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp he.ge)
  rw [S.total_sq hc.measurable le_rfl,Fields.bulk,square_norm,
    (S.framed Ψ).metricFamily.lintegral_dV hn hl]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  let G : S.M → ℝ≥0∞ := fun p => ‖S.len U p‖ₑ ^ 2 * ENNReal.ofReal (S.n p)
  have hG : Measurable G := (hc.measurable.enorm.pow_const 2).mul
    S.n_smooth.mdifferentiable.continuous.measurable.ennreal_ofReal
  have hj : Measurable fun z : S.Leaf ⟨t,ht⟩ => G z.val := hG.comp measurable_subtype_coe
  refine Eq.trans (lintegral_congr fun x => ?_)
    (((S.framed_leaf Ψ ⟨t,ht⟩).lintegral_comp hj).trans
      ((S.flow_volume ⟨t,ht⟩).lintegral_comp hj).symm)
  rw [S.framed_len Ψ h (z := (t,x)) ⟨ht,mem_univ x⟩,mul_comm]
  rfl

/-- The length of the differential of a function of the labels for the leaf metric. -/
theorem covectorLength_label (t : S.J) {f : Harmonic.X → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Harmonic.X) :
    Green.covectorLength ((S.framed Ψ).leafMetric t) (mvfderiv S₃ f) x =
      Framed.len ((S.framed Ψ).ds fun z => f z.2) (t,x) := by
  have hz : (t.val,x) ∈ slab S.τ := ⟨t.property,mem_univ x⟩
  have h := CoordinateDensity.covectorSq_frame
    (((S.framed Ψ).leaf_riemannian t.property).toSmoothMetric.invertible x)
    ((S.framed Ψ).leafFrame_ortho hz) (mvfderiv S₃ f x)
  rw [CoordinateDensity.covectorSq_real] at h
  refine congrArg Real.sqrt (h.trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [Real.norm_eq_abs,sq_abs]
  refine congrArg (· ^ 2) ?_
  have hd := (S.framed Ψ).fderiv_slice (f := fun z => f z.2)
    (hf.comp contDiff_snd).contDiffOn t.property x i
  refine Eq.trans ?_ hd
  refine (congrArg (mvfderiv S₃ f x) ((S.framed Ψ).leafFrame_apply hz i)).trans ?_
  exact DFunLike.congr_fun (mfderiv_eq_fderiv (f := f) (x := x)) _

/-- A test with finitely many components is a test array of the slab, so the dual norm on the
product is at most the one of the slab. -/
theorem framed_dual {Z : ι → S.M → ℝ} {Q : ι → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ slab S.τ, Q a z = Z a (S.coords Ψ z)) (t : S.J) :
    (S.framed Ψ).arrayDual t Q ≤ S.dual Z t := by
  rw [S.dual_labels Ψ Z t]
  refine iSup₂_le fun φ hφ => ?_
  let ψ : ι → Harmonic.X → ℝ := fun a x => φ x a
  have hψ : LabelTest ψ := fun a =>
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) a : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.comp φ.contDiff,
      φ.hasCompactSupport.comp_left (g := fun v : EuclideanSpace ℝ ι => v a) rfl⟩
  let ℓ : ι → Harmonic.X → ℝ := fun a x =>
    Framed.len ((S.framed Ψ).ds fun z => ψ a z.2) (t,x)
  have hs (a : ι) : ContDiffOn ℝ ∞ (fun z : ChartPoint => ψ a z.2) (slab S.τ) :=
    ((hψ a).1.comp contDiff_snd).contDiffOn
  have hc (a : ι) : Continuous (ℓ a) :=
    Framed.len_continuous (fun i => (S.framed Ψ).ds_smooth (hs a) i) t.property
  have hq : ∫⁻ x, ENNReal.ofReal (∑ a, ℓ a x ^ 2) ∂(S.framed Ψ).leaf t ≤ 1 := by
    have h₂ : (S.framed Ψ).testSize t φ ^ 2 ≤ 1 := pow_le_one₀ zero_le hφ
    rw [Fields.testSize,square_norm] at h₂
    refine (lintegral_congr fun x => ?_).trans_le h₂
    have hx : ∑ a, Restart.Completed.length ((S.framed Ψ).g (t,x))
        (fderiv ℝ (fun y => φ y a) x) ^ 2 = ∑ a, ℓ a x ^ 2 := Finset.sum_congr rfl fun a _ =>
      congrArg (· ^ 2) ((S.framed Ψ).length_slice (hs a) t.property x)
    have hn : 0 ≤ ∑ a, ℓ a x ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    rw [hx,Real.enorm_of_nonneg (Real.sqrt_nonneg _),← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt hn]
  have he : labelEnergy (S.framed Ψ) t ψ ≤ 1 := by
    have h₁ : labelEnergy (S.framed Ψ) t ψ = ∑ a, ∫ x, ℓ a x ^ 2 ∂(S.framed Ψ).leaf t :=
      Finset.sum_congr rfl fun a _ => integral_congr_ae (.of_forall fun x =>
        congrArg (· ^ 2) (S.covectorLength_label Ψ t (hψ a).1 x))
    have hi (a : ι) : Integrable (fun x => ℓ a x ^ 2) ((S.framed Ψ).leaf t) := by
      refine ⟨((hc a).pow 2).aestronglyMeasurable,?_⟩
      refine (lintegral_mono fun x => ?_).trans_lt (hq.trans_lt ENNReal.one_lt_top)
      rw [Real.enorm_of_nonneg (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun a => ℓ a x ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ a))
    rw [h₁,← integral_finsetSum _ fun a _ => hi a,integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x => Finset.sum_nonneg fun a _ => sq_nonneg _)
      (continuous_finsetSum _ fun a _ => (hc a).pow 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (hq.trans_eq ENNReal.ofReal_one.symm)
  refine le_iSup_of_le ψ (le_iSup₂_of_le hψ he (le_of_eq ?_))
  refine congrArg (fun r : ℝ => ENNReal.ofReal |r|) (integral_congr_ae (.of_forall fun x => ?_))
  exact Finset.sum_congr rfl fun a _ => congrArg (· * φ x a) (h a (t,x) ⟨t.property,mem_univ x⟩)

/-- The square integrals in time of the dual norms. -/
theorem framed_dualNorm {Z : ι → S.M → ℝ} {Q : ι → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ slab S.τ, Q a z = Z a (S.coords Ψ z)) :
    (S.framed Ψ).mixedArrayDual Q ≤ S.dualNorm Z S.τ := by
  rw [Fields.mixedArrayDual_eq,dualNorm,restrict_Ioo_eq_restrict_Icc]
  refine eLpNorm_mono_enorm_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [enorm_eq_self,enorm_eq_self,S.dualAt_eq Z ⟨t,ht⟩]
  exact S.framed_dual Ψ h ⟨t,ht⟩

end Curvature.Strategy.Slab
