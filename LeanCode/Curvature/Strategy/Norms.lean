import Curvature.Strategy.Arrays

/-!
# Mixed norms on a framed slab

Item (N2) of `st:strategyoftheproof:setting`. Times carry Lebesgue measure on `(0,τ)`, the
leaves carry their Riemannian measures and time suprema are essential. The leaf norms are
computed in the labels of the initial leaf, which is the same number since the flow
preserves the measures. All extended norms of Borel arrays are Borel functions of time.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

/-- Extended section norms of a jointly measurable function are measurable, for every exponent. -/
theorem measurable_section_norm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {F : α × β → ℝ} (hF : Measurable F) (q : ℝ≥0∞) :
    Measurable fun a => eLpNorm (fun b => F (a,b)) q ν := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [eLpNorm_exponent_zero]
    exact measurable_const
  rcases eq_or_ne q ⊤ with rfl | hq'
  · refine measurable_of_Ioi fun c => ?_
    have he : (fun a => eLpNorm (fun b => F (a,b)) ⊤ ν) ⁻¹' Ioi c =
        (fun a => ν (Prod.mk a ⁻¹' {z | c < ‖F z‖ₑ})) ⁻¹' Ioi 0 := by
      ext a
      rw [mem_preimage,mem_preimage,mem_Ioi,mem_Ioi,pos_iff_ne_zero,Ne,eLpNorm_exponent_top,
        eLpNormEssSup_eq_essSup_enorm,← not_le,not_iff_not]
      constructor
      · intro h
        have hb := (ENNReal.ae_le_essSup fun b => ‖F (a,b)‖ₑ).mono fun _ hx => hx.trans h
        exact (ae_iff.mp hb).symm ▸ congrArg ν (by ext b; simp)
      · intro h
        exact essSup_le_of_ae_le c (ae_iff.mpr (h ▸ congrArg ν (by ext b; simp)))
    rw [he]
    exact measurable_measure_prodMk_left (measurableSet_lt measurable_const hF.enorm) measurableSet_Ioi
  · simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq']
    exact ((hF.enorm.pow_const q.toReal).lintegral_prod_right').pow_const _

local notation "A₄" => 𝓡∂ 4

namespace Slab

universe u
variable (S : Slab.{u})

/-- The product on the closed interval. -/
def home : S.J × S.Leaf S.zero ≃ₜ S.M := (S.maximal.parametrization S.zero).homeo

theorem home_apply (z : S.J × S.Leaf S.zero) : S.home z = S.X (z.1,z.2) := rfl

/-- The `L^q` norm of a function on the leaf at time `u`, in the initial labels. -/
def slice (q : ℝ≥0∞) (f : S.M → ℝ) (u : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun z : S.Leaf S.zero => f (S.X (u,z))) q (S.μ S.zero)

/-- The label norm is the intrinsic norm on the leaf. -/
theorem slice_eq (q : ℝ≥0∞) (f : S.M → ℝ) (u : S.J) :
    S.slice q f u = eLpNorm (fun z : S.Leaf u => f z.val) q (S.μ u) := by
  rw [← (S.flow_volume u).map_eq]
  exact ((S.flow u).toHomeomorph.measurableEmbedding.eLpNorm_map_measure
    (f := S.flow u) (g := fun z : S.Leaf u => f z.val)).symm

/-- Leaf norms of a Borel function are Borel in time, including the essential supremum. -/
theorem measurable_slice {f : S.M → ℝ} (hf : Measurable f) (q : ℝ≥0∞) :
    Measurable fun u : S.J => S.slice q f u :=
  measurable_section_norm (F := fun z : S.J × S.Leaf S.zero => f (S.home z))
    (hf.comp S.home.continuous.measurable) q

theorem aemeasurable_slice {f : S.M → ℝ} (hf : Measurable f) (q : ℝ≥0∞) {I : Set ℝ}
    (hI : I ⊆ S.J.carrier) : AEMeasurable (S.slice q f) (volume.restrict I) := by
  have hJ : MeasurableSet S.J.carrier := measurableSet_Icc
  have h : AEMeasurable (S.slice q f) (volume.restrict S.J.carrier) :=
    (aemeasurable_restrict_iff_comap_subtype hJ).mpr (S.measurable_slice hf q).aemeasurable
  exact h.mono_measure (Measure.restrict_mono hI le_rfl)

/-- The norm `L^p_t L^q` over the times in `I`. The full slab has `I = (0,τ)`. -/
def mixed (I : Set ℝ) (p q : ℝ≥0∞) (f : S.M → ℝ) : ℝ≥0∞ :=
  eLpNorm (S.slice q f) p (volume.restrict I)

theorem mixed_mono {I I' : Set ℝ} (h : I ⊆ I') (p q : ℝ≥0∞) (f : S.M → ℝ) :
    S.mixed I p q f ≤ S.mixed I' p q f :=
  eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

/-- The end times do not contribute. -/
theorem mixed_open (s : ℝ) (p q : ℝ≥0∞) (f : S.M → ℝ) :
    S.mixed (Ioo 0 s) p q f = S.mixed (Icc 0 s) p q f := by
  rw [mixed,mixed,restrict_Ioo_eq_restrict_Icc]

/-- The norm `L^2` over the part of the slab at times at most `s`. -/
def total (s : ℝ) (f : S.M → ℝ) : ℝ≥0∞ := eLpNorm f 2 (S.dM.restrict (S.cut s))

theorem total_last (f : S.M → ℝ) : S.total S.τ f = eLpNorm f 2 S.dM := by
  rw [total,cut_last,Measure.restrict_univ]

/-- The ordinary supremum of a continuous function. -/
def sup (f : S.M → ℝ) : ℝ≥0∞ := ⨆ p, ‖f p‖ₑ

/-- Spacetime integrals are iterated integrals over the times and the initial labels. -/
theorem integral_product {F : S.M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂S.dM = ∫⁻ u in S.J.carrier, ∫⁻ z, F (S.X (u,z)) *
      ENNReal.ofReal (S.n (S.X (u,z))) ∂S.μ S.zero := by
  have h := S.product.spacetime_integral (EuclideanSpace.basisFun (Fin 4) ℝ)
    (EuclideanSpace.basisFun (Fin 3) ℝ) (S.maximal.normal_maximal S.zero) S.zero hF
  have hb : S.product.measure (EuclideanSpace.basisFun (Fin 3) ℝ) S.zero = S.μ S.zero :=
    S.maximal.base_volume S.zero
  rw [hb] at h
  exact h

theorem cut_measurable (s : ℝ) : MeasurableSet (S.cut s) :=
  (isClosed_Icc.preimage S.maximal.clock_smooth.continuous).measurableSet

/-- The square of the spacetime norm is the time integral of the leaf integrals with the lapse. -/
theorem total_sq {f : S.M → ℝ} (hf : Measurable f) {s : ℝ} (hs : s ≤ S.τ) :
    S.total s f ^ 2 = ∫⁻ u in Icc 0 s, ∫⁻ z, ‖f (S.X (u,z))‖ₑ ^ 2 *
      ENNReal.ofReal (S.n (S.X (u,z))) ∂S.μ S.zero := by
  have hF : Measurable ((S.cut s).indicator fun p => ‖f p‖ₑ ^ 2) :=
    (hf.enorm.pow_const 2).indicator (S.cut_measurable s)
  have hJ : Icc 0 s ∩ S.J.carrier = Icc 0 s := inter_eq_left.mpr (Icc_subset_Icc_right hs)
  have h₂ : eLpNorm f 2 (S.dM.restrict (S.cut s)) ^ 2 =
      ∫⁻ p, ‖f p‖ₑ ^ 2 ∂S.dM.restrict (S.cut s) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := S.dM.restrict (S.cut s))
      (p := 2) (by norm_num)
    simpa only [NNReal.coe_ofNat,ENNReal.rpow_ofNat,ENNReal.coe_ofNat] using h
  rw [total,h₂,← lintegral_indicator (S.cut_measurable s),S.integral_product hF,← hJ,
    ← Measure.restrict_restrict measurableSet_Icc,← lintegral_indicator measurableSet_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have ht (z : S.Leaf S.zero) : S.t (S.X (u,z)) = u := S.t_X ⟨u,hu⟩ z
  by_cases h : u ∈ Icc 0 s
  · rw [indicator_of_mem h]
    refine lintegral_congr fun z => ?_
    rw [indicator_of_mem (show S.X (u,z) ∈ S.cut s by rw [cut,mem_preimage,ht]; exact h)]
  · rw [indicator_of_notMem h]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    rw [indicator_of_notMem (show S.X (u,z) ∉ S.cut s by rw [cut,mem_preimage,ht]; exact h),zero_mul]

end Slab
end Curvature.Strategy
