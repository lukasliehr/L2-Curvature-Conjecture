import Curvature.Optical.Buffer.TimeFace

/-!
# Arrays on the slab depending on an angle

For `st:a19-optical-buffer:freezing`. The arrays are Borel at each fixed angle and continuously
differentiable in position and angle at each fixed time. Difference quotients show that the spatial
gradients and the angular differentials at a fixed angle are Borel as well. A curve lemma combines
the fundamental theorem of calculus with Minkowski's inequality.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Initial.Cap.Outer (lift)
open Initial.Coercivity (radial)

/-- A limit of difference quotients of measurable functions is measurable. -/
theorem measurable_slope {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {g : ℝ → X → E} {g' : X → E}
    (hg : ∀ s, Measurable (g s)) (hd : ∀ x, HasDerivAt (fun s => g s x) (g' x) 0) :
    Measurable g' := by
  have h1 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by positivity : (0:ℝ) < 1/((n:ℝ)+1)).ne'⟩
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) x => (1/((n:ℝ)+1))⁻¹ • (g (0 + 1/((n:ℝ)+1)) x - g 0 x))
    (fun n => ((hg _).sub (hg _)).const_smul _) ?_
  exact tendsto_pi_nhds.mpr fun x => (hasDerivAt_iff_tendsto_slope_zero.mp (hd x)).comp h1

section Curve

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Φ : ℝ → X → E}
    (hc : ∀ x, ContDiff ℝ 1 fun s => Φ s x) (hΦ : ∀ s, Measurable (Φ s))
include hc hΦ

theorem measurable_curve : Measurable fun z : X × ℝ => deriv (fun s => Φ s z.1) z.2 := by
  have h1 : Measurable (Function.uncurry Φ) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => (hc x).continuous) hΦ
  refine measurable_slope (g := fun s z => Φ (z.2 + s) z.1) (fun s =>
    h1.comp (g := Function.uncurry Φ) (f := fun z : X × ℝ => (z.2 + s,z.1))
      ((measurable_snd.add_const s).prodMk measurable_fst)) fun z => ?_
  have h2 := ((hc z.1).differentiable one_ne_zero z.2).hasDerivAt
  rw [← add_zero z.2] at h2
  exact (h2.comp_const_add z.2 0).congr_deriv (by rw [add_zero])

/-- The increment of a family of curves in `L²`, by the fundamental theorem of calculus and
Minkowski's inequality. -/
theorem curve_norm {μ : Measure X} [SigmaFinite μ] {a b : ℝ} {N : ℝ≥0∞}
    (hN : ∀ s ∈ Icc a b, eLpNorm (fun x => deriv (fun s => Φ s x) s) 2 μ ≤ N) {σ ρ : X → ℝ}
    (hσ : ∀ᵐ x ∂μ, σ x ∈ Icc a b) (hρ : ∀ᵐ x ∂μ, ρ x ∈ Icc a b) :
    eLpNorm (fun x => Φ (σ x) x - Φ (ρ x) x) 2 μ ≤ ENNReal.ofReal (b - a) * N := by
  have h1 (x : X) {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (hrs : r ≤ s) :
      ‖Φ s x - Φ r x‖ₑ ≤ ∫⁻ w in Icc a b, ‖deriv (fun s => Φ s x) w‖ₑ :=
    (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hc x).contDiffOn hrs).trans
      (lintegral_mono_set (Icc_subset_Icc hr.1 hs.2))
  have h2 : ∀ᵐ x ∂μ, ‖Φ (σ x) x - Φ (ρ x) x‖ₑ ≤
      ‖∫⁻ w in Icc a b, ‖deriv (fun s => Φ s x) w‖ₑ‖ₑ := by
    filter_upwards [hσ,hρ] with x h3 h4
    rcases le_total (ρ x) (σ x) with h5 | h5
    · exact h1 x h4 h3 h5
    · rw [enorm_sub_rev]
      exact h1 x h3 h4 h5
  refine (eLpNorm_mono_enorm_ae h2).trans ?_
  refine (norm_integral_le (H := fun z : X × ℝ => ‖deriv (fun s => Φ s z.1) z.2‖ₑ)
    (measurable_curve hc hΦ).enorm).trans ?_
  refine (setLIntegral_mono' measurableSet_Icc fun s hs => (eLpNorm_enorm _).trans_le
    (hN s hs)).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc,mul_comm]

end Curve

variable {S Λ : ℝ} {ι : Type*} [Fintype ι]

/-- An array on `[0,S] × ℝ³ × S²` which is Borel at each fixed angle and continuously
differentiable in `(x,ϑ)` at each fixed time, the included endpoints too. -/
structure SlabArray (S : ℝ) (F : ℝ × Space → Sphere → EuclideanSpace ℝ ι) : Prop where
  borel : ∀ θ, Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict fun p => F p θ)
  smooth : ∀ t ∈ Icc (0:ℝ) S, ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,EuclideanSpace ℝ ι) 1
    fun z : Space × Sphere => F (t,z.1) z.2

/-- The square sum of the `g_t` lengths of the spatial gradients of the components. -/
def gradSize (B : BufferSlab S Λ) (F : ℝ × Space → Sphere → EuclideanSpace ℝ ι) (θ : Sphere)
    (p : ℝ × Space) : ℝ := SliceFrame.dsize B.slab (fun i p => F p θ i) p

/-- The square sum of the Euclidean lengths of the coordinate gradients of the components. -/
def coordSize (F : ℝ × Space → Sphere → EuclideanSpace ℝ ι) (θ : Sphere) (p : ℝ × Space) : ℝ :=
  √(∑ i, ‖fderiv ℝ (fun x => F (p.1,x) θ i) p.2‖^2)

/-- The operator norm of the angular differential at fixed `(t,x)`. -/
def angleSize (F : ℝ × Space → Sphere → EuclideanSpace ℝ ι) (θ : Sphere) (p : ℝ × Space) : ℝ :=
  ‖angularD (F p) θ‖

namespace SlabArray

variable {F : ℝ × Space → Sphere → EuclideanSpace ℝ ι} (hF : SlabArray S F) {t : ℝ}
include hF

section Slice

variable (ht : t ∈ Icc 0 S)
include ht

theorem slice_smooth (θ : Sphere) : ContDiff ℝ 1 fun x => F (t,x) θ :=
  ((hF.smooth t ht).comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem component (θ : Sphere) (x w : Space) (i : ι) :
    fderiv ℝ (fun x => F (t,x) θ) x w i = fderiv ℝ (fun x => F (t,x) θ i) x w := by
  have h1 := ((hF.slice_smooth ht θ).differentiable one_ne_zero x).hasFDerivAt
  exact (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h1).fderiv w).symm

/-- The derivative in a direction is bounded by the lengths of the direction and the gradients. -/
theorem fderiv_le (B : BufferSlab S Λ) (θ : Sphere) (x w : Space) :
    ‖fderiv ℝ (fun x => F (t,x) θ) x w‖ ≤ B.slab.length (t,x) w * gradSize B F θ (t,x) := by
  have hg := B.slab.riemannian t ht
  have h0 : ∀ v : Space, 0 ≤ B.slab.slice (t,x) v v := fun v =>
    (mul_nonneg (inv_nonneg.mpr B.Λ_pos.le) (sq_nonneg _)).trans (B.lower t ht x v)
  change _ ≤ √(B.slab.slice (t,x) w w) * _
  rw [EuclideanSpace.norm_eq,gradSize,SliceFrame.dsize,← Real.sqrt_mul (h0 w)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs,hF.component ht,← component_pair B ht (f := fun i p => F p θ i),
    mul_comm]
  exact LinearMap.BilinForm.apply_sq_le_of_symm (B.slab.slice (t,x)).toBilinForm h0
    ⟨fun v w => hg.symm x v w⟩ _ _

omit hF in
/-- The metric length of the gradients is at most `√Λ` times the Euclidean one. -/
theorem gradSize_le (B : BufferSlab S Λ) (θ : Sphere) (x : Space) :
    gradSize B F θ (t,x) ≤ √Λ * coordSize F θ (t,x) := by
  rw [gradSize,SliceFrame.dsize,coordSize,← Real.sqrt_mul B.Λ_pos.le]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨G,hG⟩ : ∃ G, G = B.slab.grad (t,x) fun p => F p θ i := ⟨_,rfl⟩
  rw [← hG]
  have h1 : B.slab.slice (t,x) G G ≤ ‖fderiv ℝ (fun x => F (t,x) θ i) x‖ * ‖G‖ := by
    have h2 := component_pair B ht (f := fun i p => F p θ i) i x G
    rw [← hG] at h2
    rw [h2]
    exact (le_abs_self _).trans ((fderiv ℝ (fun x => F (t,x) θ i) x).le_opNorm G)
  have h2 := B.lower t ht x G
  have hΛ := B.Λ_pos
  have h3 : ‖G‖^2 ≤ Λ * B.slab.slice (t,x) G G := by
    rw [inv_mul_le_iff₀ hΛ] at h2
    exact h2
  obtain ⟨d,hd⟩ : ∃ d, d = ‖fderiv ℝ (fun x => F (t,x) θ i) x‖ := ⟨_,rfl⟩
  have h4 : 0 ≤ d := hd ▸ norm_nonneg _
  change B.slab.slice (t,x) G G ≤ Λ * ‖fderiv ℝ (fun x => F (t,x) θ i) x‖^2
  rw [← hd] at h1 ⊢
  have h5 := norm_nonneg G
  have h6 : ‖G‖ ≤ Λ * d := by
    by_contra h7
    push Not at h7
    have h8 : 0 < ‖G‖ := (mul_nonneg hΛ.le h4).trans_lt h7
    nlinarith [mul_le_mul_of_nonneg_left h1 hΛ.le]
  nlinarith [mul_le_mul_of_nonneg_left h6 h4]

end Slice

variable (hS : 0 ≤ S)
include hS

theorem global_borel (θ : Sphere) : Measurable fun p => F (slabMap S p) θ :=
  slabMap_measurable hS (hF.borel θ)

theorem spatial_borel (θ : Sphere) (w : Space) : Measurable fun p : ℝ × Space =>
    fderiv ℝ (fun x => F ((slabMap S p).1,x) θ) p.2 w := by
  refine measurable_slope (g := fun s p => F (slabMap S (p.1,p.2 + s • w)) θ) (fun s =>
    (hF.global_borel hS θ).comp (measurable_fst.prodMk (measurable_snd.add_const _))) fun p => ?_
  have h1 := ((hF.slice_smooth (slabMap_mem hS p).1 θ).differentiable one_ne_zero p.2).hasFDerivAt
  exact h1.hasLineDerivAt w

theorem angular_borel (θ : Sphere) (e : planeAt θ) : Measurable fun p : ℝ × Space =>
    angularD (F (slabMap S p)) θ e := by
  refine measurable_slope (g := fun s p => F (slabMap S p) (radial (θ.val + s • e.val)))
    (fun s => hF.global_borel hS _) fun p => ?_
  have h2 := hF.smooth _ (slabMap_mem hS p).1
  have h3 := (lift_differentiable h2 p.2 θ).hasFDerivAt.hasLineDerivAt ((0:Space),e.val)
  have h4 := angularD_lift h2 p.2 θ e
  rw [← h4] at h3
  refine HasDerivAt.congr_of_eventuallyEq h3 (.of_forall fun s => ?_)
  change _ = lift _ ((p.2,θ.val) + s • ((0:Space),e.val))
  rw [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
  rfl

theorem angleSize_borel (θ : Sphere) : Measurable fun p => angleSize F θ (slabMap S p) := by
  let a := PhaseSlab.planeBasis θ
  have h1 : Continuous fun w : Fin 2 → EuclideanSpace ℝ ι =>
      ‖∑ i, (innerSL ℝ (a i)).smulRight (w i)‖ := by fun_prop
  have h2 := h1.measurable.comp (measurable_pi_iff.mpr fun i => hF.angular_borel hS θ (a i))
  refine Eq.subst (motive := Measurable) (funext fun p => ?_) h2
  rw [Function.comp_apply,angleSize]
  congr 1
  ext1 e
  conv_rhs => rw [← a.sum_repr e]
  simp only [sum_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,map_sum,map_smul,
    a.repr_apply_apply]

theorem gradSize_borel (B : BufferSlab S Λ) (θ : Sphere) :
    Measurable fun p => gradSize B F θ (slabMap S p) := by
  obtain ⟨φ,hφ⟩ : ∃ φ : ι → ℝ × Space → Space →L[ℝ] ℝ, φ = fun i p =>
    fderiv ℝ (fun x => F ((slabMap S p).1,x) θ i) p.2 := ⟨_,rfl⟩
  have h1 (i : ι) : Measurable (φ i) := by
    have h2 (p : ℝ × Space) : φ i p =
        ∑ j, (fderiv ℝ (fun x => F ((slabMap S p).1,x) θ) p.2 (EuclideanSpace.single j 1)) i •
          (EuclideanSpace.proj j : Space →L[ℝ] ℝ) := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [hF.component (slabMap_mem hS p).1,hφ,sum_apply,smul_apply,smul_eq_mul]
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
      simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [show φ i = _ from funext h2]
    exact Finset.measurable_sum _ fun j _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (hF.spatial_borel hS θ (EuclideanSpace.single j 1))).smul_const _
  have h2 : Continuous fun p => (B.slab.slice (slabMap S p)).inverse := by
    have h3 : Continuous fun p => B.slab.slice (slabMap S p) :=
      slabMap_comp hS fun p hp => (B.slice_smooth p hp).regular hp |>.continuousWithinAt
    exact continuous_iff_continuousAt.mpr fun p =>
      ContinuousAt.comp (g := ContinuousLinearMap.inverse)
        (f := fun p => B.slab.slice (slabMap S p))
        ((PhaseSlab.slice_invertible (D := B.slab) (p := slabMap S p)
          (slabMap_mem hS p).1).contDiffAt_map_inverse (n := 0)).continuousAt h3.continuousAt
  have h3 : Continuous fun z : ((Space →L[ℝ] ℝ) →L[ℝ] Space) × (Space →L[ℝ] ℝ) =>
      z.2 (z.1 z.2) := by
    fun_prop
  have h4 (p : ℝ × Space) : gradSize B F θ (slabMap S p) =
      √(∑ i, φ i p ((B.slab.slice (slabMap S p)).inverse (φ i p))) := by
    have hi := PhaseSlab.slice_invertible (D := B.slab) (p := slabMap S p) (slabMap_mem hS p).1
    rw [gradSize,SliceFrame.dsize]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    have h5 : B.slab.slice (slabMap S p) (B.slab.grad (slabMap S p) fun p => F p θ i) = φ i p :=
      ContinuousLinearMap.ext fun w => by
        rw [hφ]
        exact component_pair B (slabMap_mem hS p).1 (f := fun i p => F p θ i) i p.2 w
    rw [h5,← h5,hi.inverse_apply_self]
  rw [show (fun p => gradSize B F θ (slabMap S p)) = _ from funext h4]
  exact (Finset.measurable_sum _ fun i _ => h3.measurable.comp (h2.measurable.prodMk (h1 i))).sqrt

end SlabArray
end Curvature.Optical.Buffer
