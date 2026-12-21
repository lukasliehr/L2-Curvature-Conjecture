import Curvature.Green.Capacity.Sobolev.Partition

/-!
# Derivatives of an arbitrary admissible partition

For `sc:green:AE-Sobolev`, the derivative is zero off the compact
core, including for the noncompact end members. Use the actual
essential supremum in the product inequality.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Bundle
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green.Capacity.Partition

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (tests smooth frame d)
local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {N : ℕ} {R₀ Λ : ℝ} {A : AEEnds hg N R₀ Λ}
    {ι : Type*} [Fintype ι] (P : Partition A ι) (i : ι ⊕ Fin N)

theorem le_one (x : M) : P.ρ i x ≤ 1 :=
  (Finset.single_le_sum (f := fun j => P.ρ j x) (fun j _ => P.nonneg j x)
    (Finset.mem_univ i)).trans_eq (P.sum x)

theorem compact (j : ι) : HasCompactSupport (P.ρ (.inl j)) :=
  A.core_compact.of_isClosed_subset (isClosed_tsupport _) (P.inside j)

theorem off_core {x : M} (hx : x ∉ A.core) : hg.differentialNorm (P.ρ i) x = 0 := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp (notMem_compl_iff.mp hx)
  by_cases h : i = .inr j
  · subst i
    let V := endTail (A.chart j) (4*(R₀+1))
    have he : P.ρ (.inr j) =ᶠ[𝓝 x] fun _ => 1 :=
      ((endTail_open _ _).eventually_mem (show x ∈ V from hj)).mono fun y hy =>
        P.one j y ⟨hy.1,le_of_lt hy.2⟩
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
    have hh : mfderiv I ℝ₀ (P.ρ (.inr j)) x = 0 := by
      rw [he.mfderiv_eq]
      exact mfderiv_const
    unfold IsRiemannian.differentialNorm
    rw [hh]
    exact norm_zero (E := TangentSpace I x →L[ℝ] TangentSpace ℝ₀ (P.ρ (.inr j) x))
  · apply hg.differentialNorm_eq_zero
    intro hi
    cases i with
    | inl k => exact hx (P.inside k hi)
    | inr k =>
      have hn : k ≠ j := fun he => h (congrArg Sum.inr he)
      exact Set.disjoint_left.mp (A.disjoint hn) (P.outside k hi).1 hj.1

theorem derivative_product (u : tests M) (x : M) :
    hg.differentialNorm (P.ρ i * u.val) x ≤ hg.differentialNorm u.val x +
      hg.differentialNorm (P.ρ i) x * |u.val x| := by
  let U := frame hg
  have he : d hg U (P.ρ i * u.val) x =
      P.ρ i x • d hg U u.val x + u.val x • d hg U (P.ρ i) x := by
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
    simp only [d,gradient,mvfderiv_mul ((P.regular i).mdifferentiable (by simp) x)
      ((smooth u).mdifferentiable (by simp) x),map_add,map_smul]
  rw [← LapseEnergy.norm_d hg U,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (P.nonneg _ _),Real.norm_eq_abs,
    LapseEnergy.norm_d,LapseEnergy.norm_d,mul_comm |u.val x|]
  exact add_le_add (mul_le_of_le_one_left (hg.differentialNorm_nonneg _ _) (P.le_one _ _)) le_rfl

variable [MeasurableSpace M] [BorelSpace M]

def D := (eLpNorm (hg.differentialNorm (P.ρ i)) ⊤ (volumeMeasure hg)).toReal

theorem D_nonneg : 0 ≤ P.D i := ENNReal.toReal_nonneg

theorem D_finite : eLpNorm (hg.differentialNorm (P.ρ i)) ⊤ (volumeMeasure hg) < ⊤ := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  have hc := hg.continuous_differentialNorm ((P.regular i).of_le (by simp))
  have hk : HasCompactSupport (hg.differentialNorm (P.ρ i)) :=
    HasCompactSupport.of_support_subset_isCompact A.core_compact
      (Function.support_subset_iff'.mpr fun _ hx => P.off_core i hx)
  exact (hc.memLp_of_hasCompactSupport hk).2

theorem D_ae : ∀ᵐ x ∂volumeMeasure hg, hg.differentialNorm (P.ρ i) x ≤ P.D i := by
  have hh : ∀ᵐ x ∂volumeMeasure hg, ‖hg.differentialNorm (P.ρ i) x‖ₑ ≤
      eLpNorm (hg.differentialNorm (P.ρ i)) ⊤ (volumeMeasure hg) := by
    rw [eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  filter_upwards [hh] with x hx
  rw [Real.enorm_of_nonneg (hg.differentialNorm_nonneg _ _)] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal (P.D_finite i).ne).mp hx

theorem product (u : tests M) :
    eLpNorm (hg.differentialNorm (P.ρ i * u.val)) 2 (volumeMeasure hg) ≤
      eLpNorm (hg.differentialNorm u.val) 2 (volumeMeasure hg) +
      ENNReal.ofReal (P.D i) * eLpNorm u.val 2 ((volumeMeasure hg).restrict A.core) := by
  let v := A.core.indicator (fun x => |u.val x|)
  have hv : Measurable v := (smooth u).continuous.abs.measurable.indicator A.core_compact.measurableSet
  have hu := hg.continuous_differentialNorm ((smooth u).of_le (by simp))
  have hh : ∀ᵐ x ∂volumeMeasure hg, ‖hg.differentialNorm (P.ρ i * u.val) x‖ ≤
      ‖(hg.differentialNorm u.val + P.D i • v) x‖ := by
    filter_upwards [P.D_ae i] with x hx
    rw [Real.norm_of_nonneg (hg.differentialNorm_nonneg _ _)]
    refine (P.derivative_product i u x).trans (le_trans ?_ (Real.le_norm_self _))
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine add_le_add le_rfl ?_
    unfold v
    by_cases h : x ∈ A.core
    · rw [indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    · rw [indicator_of_notMem h,P.off_core i h,zero_mul,mul_zero]
  refine (eLpNorm_mono_ae hh).trans ((eLpNorm_add_le hu.aestronglyMeasurable
    (hv.aestronglyMeasurable.const_smul _) (by norm_num)).trans_eq ?_)
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (P.D_nonneg _)]
  unfold v
  rw [eLpNorm_indicator_eq_eLpNorm_restrict A.core_compact.measurableSet]
  simpa only [Real.norm_eq_abs] using congrArg (fun y =>
    eLpNorm (hg.differentialNorm u.val) 2 (volumeMeasure hg) + ENNReal.ofReal (P.D i) * y)
      (eLpNorm_norm (μ := (volumeMeasure hg).restrict A.core) (p := 2) u.val)

end Curvature.Green.Capacity.Partition
