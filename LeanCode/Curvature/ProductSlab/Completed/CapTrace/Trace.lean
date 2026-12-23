import Curvature.ProductSlab.Completed.CapTrace.Pair
import Curvature.Strichartz.Parametrix.Derivatives
import Curvature.Strichartz.Parametrix.Windows

/-!
# One signed annular trace on a leaf

Lemma `st:wave:cap-trace` on one leaf with Cartesian labels. The signed eikonal equation gives
`q₀ = -σ|d_xp|_g` on the leaf, so the traces of `S_σf` and `TS_σf` are `(2π)^{3/2}y_f`. The
bounds for `y_f` give the classes of the Cartesian derivatives and both initial inequalities with
the constant `(2π)^{3/2}C`. The metric is not compared with the flat one.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal NNReal Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.CapTrace

open Angular (Space Sphere)
open Chart (Form)
open FixedFace (SmoothParts smoothParts_of)
open Initial.Differentiate (T normalization radial unit)
open Initial.EnergyComparison (D Dg E Eg)
open Parabolic.Graph (Field)
open ProductSlab (capFactor capFactor_pos)
open Restart.Completed (Energy arr arrE arr₂ arrE₂ leafVolume length length₂ valueL valueL_apply)
open Restart.Completed.Background (hessian)
open RicciCoordinates (field)
open Sobolev (Gradient HasWeakGradient axis)

local notation "S₃" => 𝓘(ℝ,Space)

/-- The classes of the traces `(v,w)` in the Cartesian labels: `v ∈ L⁶`, `D_xv, w ∈ L²`, then
`D_xv, w ∈ L⁶`, and `D_x²v, D_xw ∈ L²`, all for dx and with Euclidean lengths. -/
structure TraceClasses (v w : Space → ℂ) : Prop where
  smooth_position : ContDiff ℝ ∞ v
  smooth_velocity : ContDiff ℝ ∞ w
  position : MemLp v 6 volume
  gradient : MemLp (fun x => arr (fderiv ℝ v x)) 2 volume
  velocity : MemLp w 2 volume
  gradient_six : MemLp (fun x => arr (fderiv ℝ v x)) 6 volume
  velocity_six : MemLp w 6 volume
  second : MemLp (fun x => arr₂ (fderiv ℝ (fderiv ℝ v) x)) 2 volume
  velocity_gradient : MemLp (fun x => arr (fderiv ℝ w x)) 2 volume

section Classes

variable {v w : Space → ℂ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) {y : Energy}
    (h₁ : (y.fst.value : Space → ℂ) =ᵐ[volume] v) (h₂ : (y.snd : Space → ℂ) =ᵐ[volume] w)
include hv hw h₁ h₂

/-- An energy class with smooth representatives and finite extended norm D has all classes of the
lemma. The two sixth norms use the Sobolev inequality for `ℂ³` and for `ℂ`. -/
theorem classes_of_finite (hD : D y < ⊤) : TraceClasses v w := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (m := ∞) (by simp)
  have a₁ : Continuous fun x => arr (fderiv ℝ v x) := (arrE 3 ℂ).continuous.comp hd.continuous
  have a₂ : Continuous fun x => arr₂ (fderiv ℝ (fderiv ℝ v) x) :=
    (arrE₂ 3 ℂ).continuous.comp (hd.continuous_fderiv (by simp))
  have a₃ : Continuous fun x => arr (fderiv ℝ w x) :=
    (arrE 3 ℂ).continuous.comp (hw.continuous_fderiv (by simp))
  have hs := (second_bounds hv hw h₁ h₂).trans_lt hD
  have m₁ : MemLp (fun x => arr (fderiv ℝ v x)) 2 volume :=
    (Lp.memLp y.fst.gradient).ae_eq (gradient_ae hv h₁)
  have m₂ : MemLp w 2 volume := (Lp.memLp y.snd).ae_eq h₂
  have m₃ : MemLp (fun x => arr₂ (fderiv ℝ (fderiv ℝ v) x)) 2 volume :=
    ⟨a₂.aestronglyMeasurable,le_self_add.trans_lt hs⟩
  have m₄ : MemLp (fun x => arr (fderiv ℝ w x)) 2 volume :=
    ⟨a₃.aestronglyMeasurable,le_add_self.trans_lt hs⟩
  have s₁ := (Sobolev.Homogeneous.h1_l6 (𝕜 := ℝ) m₁ (weak_covector hv .rfl).2
    fun i => memLp_piLp_iff.mp m₃ i).1
  have s₂ := (Sobolev.Homogeneous.h1_l6 (𝕜 := ℝ) m₂ (weak_scalar hw .rfl).2
    fun i => memLp_piLp_iff.mp m₄ i).1
  exact ⟨hv,hw,(Lp.memLp y.fst.value).ae_eq h₁,m₁,m₂,s₁,s₂,m₃,m₄⟩

end Classes

theorem TraceClasses.smul {v w : Space → ℂ} (h : TraceClasses v w) (c : ℝ) :
    TraceClasses (c • v) (c • w) := by
  have e₁ := fderiv_scaled h.smooth_position c
  have e₂ := second_scaled h.smooth_position c
  have e₃ := fderiv_scaled h.smooth_velocity c
  refine ⟨h.smooth_position.const_smul c,h.smooth_velocity.const_smul c,h.position.const_smul c,
    ?_,h.velocity.const_smul c,?_,h.velocity_six.const_smul c,?_,?_⟩
  · rw [e₁]
    exact h.gradient.const_smul c
  · rw [e₁]
    exact h.gradient_six.const_smul c
  · rw [e₂]
    exact h.second.const_smul c
  · rw [e₃]
    exact h.velocity_gradient.const_smul c

/-- Real multiples of an energy class have the multiples of its representatives. -/
theorem class_smul (c : ℝ) (y : Energy) {v w : Space → ℂ}
    (h₁ : (y.fst.value : Space → ℂ) =ᵐ[volume] v) (h₂ : (y.snd : Space → ℂ) =ᵐ[volume] w) :
    (((c:ℂ) • y).fst.value : Space → ℂ) =ᵐ[volume] c • v ∧
      (((c:ℂ) • y).snd : Space → ℂ) =ᵐ[volume] c • w := by
  have e₁ : ((c:ℂ) • y).fst.value = (c:ℂ) • y.fst.value :=
    (valueL_apply _).symm.trans ((map_smul valueL (c:ℂ) y.fst).trans
      (congrArg ((c:ℂ) • ·) (valueL_apply y.fst)))
  have e₂ : ((c:ℂ) • y).snd = (c:ℂ) • y.snd := rfl
  constructor
  · rw [e₁]
    filter_upwards [Lp.coeFn_smul (c:ℂ) y.fst.value,h₁] with x hx h
    rw [hx,Pi.smul_apply,h]
    rfl
  · rw [e₂]
    filter_upwards [Lp.coeFn_smul (c:ℂ) y.snd,h₂] with x hx h
    rw [hx,Pi.smul_apply,h]
    rfl

/-- All weighted spectral norms of an annular class are finite. -/
theorem radial_finite {f : Space → ℂ} (hf : Annular f) (m : ℕ) :
    spectralNorm (radialPower m f) < ⊤ := by
  obtain ⟨r₁,r₂,h₁,h₂,hA⟩ := hf.support
  refine (hf.memLp.of_le_mul (c := r₂ ^ m) (radialPower_aestronglyMeasurable hf.memLp.1 m) ?_).2
  filter_upwards [hA] with ξ hξ
  rw [radialPower_norm]
  by_cases hm : ξ ∈ {ξ : Space | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm.2 m) (norm_nonneg _)
  · rw [hξ hm,norm_zero,mul_zero,mul_zero]

/-- `‖dv‖₂ + ‖w‖₂` with `g⁻¹` in the slot and the volume `√(det g) dx`. -/
def leafOne (g : Field) (v w : Space → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => length (field g x) (fderiv ℝ v x)) 2 (leafVolume (field g)) +
    eLpNorm w 2 (leafVolume (field g))

/-- `‖∇²v‖₂ + ‖dw‖₂` with `(∇²v)_{ij} = ∂_i∂_jv - Γ^k_{ij}∂_kv`. -/
def leafTwo (g : Field) (v w : Space → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => length₂ (field g x) (hessian (field g) v x)) 2 (leafVolume (field g)) +
    eLpNorm (fun x => length (field g x) (fderiv ℝ w x)) 2 (leafVolume (field g))

section Homogeneous

variable {v w : Space → ℂ} (hv : ContDiff ℝ ∞ v) (g : Field) {c : ℝ}

theorem scaled_norm (hc : 0 ≤ c) (F : Space → ℝ) (μ : Measure Space) :
    eLpNorm (fun x => |c| * F x) 2 μ = ENNReal.ofReal c * eLpNorm F 2 μ := by
  have h := eLpNorm_const_smul |c| F 2 μ
  rw [Real.enorm_eq_ofReal (abs_nonneg c),abs_of_nonneg hc] at h
  rw [← h,abs_of_nonneg hc]
  rfl

include hv

theorem leafOne_smul (hc : 0 ≤ c) : leafOne g (c • v) (c • w) =
    ENNReal.ofReal c * leafOne g v w := by
  have h : eLpNorm (c • w) 2 (leafVolume (field g)) =
      ENNReal.ofReal c * eLpNorm w 2 (leafVolume (field g)) := by
    rw [eLpNorm_const_smul,Real.enorm_eq_ofReal hc]
  rw [leafOne,h,leafOne,mul_add,← scaled_norm hc]
  simp only [fderiv_scaled hv,Pi.smul_apply,length_smul]

theorem leafTwo_smul (hw : ContDiff ℝ ∞ w) (hc : 0 ≤ c) : leafTwo g (c • v) (c • w) =
    ENNReal.ofReal c * leafTwo g v w := by
  rw [leafTwo,leafTwo,mul_add,← scaled_norm hc,← scaled_norm hc]
  simp only [fderiv_scaled hw,hessian_scaled hv,Pi.smul_apply,length_smul,length₂_smul]

end Homogeneous

/-- The constant `(2π)^{3/2}C`. -/
def capConstant (c : ℝ≥0) : ℝ≥0 := Real.toNNReal capFactor * c

theorem capConstant_coe (c : ℝ≥0) :
    ((capConstant c : ℝ≥0) : ℝ) = (2 * Real.pi) ^ (3/2:ℝ) * c := by
  rw [capConstant,NNReal.coe_mul,Real.coe_toNNReal _ capFactor_pos.le,capFactor]

section Level

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {G : BilinearField I M} {t : M → ℝ}
    {u : M × Sphere → ℝ} {f : Space → ℂ}

/-- The trace `p(x,ω) = u(j(x),ω)` of a phase in the labels of a leaf. -/
def capPhase (u : M × Sphere → ℝ) (j : Space → M) (z : Space × Sphere) : ℝ := u (j z.1,z.2)

omit [TopologicalSpace M] in
/-- `(S_σf)|₀ = (2π)^{3/2} (2π)^{-3/2} ∫ e^{iλp} f dξ`. -/
theorem position_trace (u : M × Sphere → ℝ) (j : Space → M) (f : Space → ℂ) :
    wave u f ∘ j = capFactor • position (capPhase u j) f := by
  funext x
  change _ = capFactor • (normalization • ∫ ξ : Space,
    Initial.Differentiate.integrand (capPhase u j) (fun _ => 1) f x ξ)
  rw [smul_smul,factor_normalization,one_smul]
  rfl

omit [IsManifold I ∞ M] in
theorem wave_parts (hu : SmoothScalar (I.prod (𝓡 2)) u) (hf : Annular f) :
    SmoothParts I (wave u f) := by
  have hs := hf.wave_smooth hu
  rw [Restart.Completed.Annular.waveIntegral_eq] at hs
  exact smoothParts_of hs

variable (C : Connection.Setting I G t) {s σ : ℝ} {j : Space → M}
    (L : Connection.Level I S₃ t s j) {g : Field} (hg : leafForm G j = field g)
    (hu : SmoothScalar (I.prod (𝓡 2)) u)
    (he : ∀ x θ, mvfderiv I (fun q => u (q,θ)) (j x) (normal I G t (j x)) =
      -σ * Coarea.slope I G t (fun q => u (q,θ)) (j x))
include C L hg hu he

/-- `q₀ = -σ|d_xp|_g` on the leaf. -/
theorem time_symbol (x : Space) (θ : Sphere) :
    frameD C u 0 (j x,θ) = -σ * speed g (capPhase u j) (x,θ) := by
  have h := leaf_slope C L (hu.fixed θ) x
  rw [hg] at h
  exact (congrArg (mvfderiv I (fun q => u (q,θ)) (j x)) (C.first (j x))).trans
    ((he x θ).trans (congrArg (-σ * ·) h))

/-- `(TS_σf)|₀ = (2π)^{3/2} (2π)^{-3/2} ∫ e^{iλp}(-iσλ|d_xp|_g) f dξ`. -/
theorem velocity_trace (hf : Annular f) :
    partialD C (wave u f) 0 ∘ j = capFactor • velocity g σ (capPhase u j) f := by
  funext x
  have h (ξ : Space) : Restart.Completed.Annular.integrand u (fun w => (frameD C u 0 w : ℂ))
      (radialPower 1 f) (j x) ξ = (-σ : ℂ) * Initial.Differentiate.integrand (capPhase u j)
        (fun z => (speed g (capPhase u j) z : ℂ)) (radial f) x ξ := by
    simp only [Restart.Completed.Annular.integrand,Initial.Differentiate.integrand]
    split_ifs
    · rw [mul_zero]
    · rw [time_symbol C L hg hu he,radialPower,radial,pow_one,Complex.ofReal_mul,
        Complex.ofReal_neg,capPhase]
      ring
  rw [Function.comp_apply,partialD_wave C hu (hf.moment 1) 0]
  change Complex.I * (∫ ξ, Restart.Completed.Annular.integrand u _ _ (j x) ξ) =
    capFactor • ((-(Complex.I * σ)) • (normalization • ∫ ξ : Space,
      Initial.Differentiate.integrand (capPhase u j) _ (radial f) x ξ))
  rw [integral_congr_ae (Eventually.of_forall h),integral_const_mul,smul_comm capFactor,smul_smul,
    factor_normalization,one_smul,smul_eq_mul]
  ring

omit hu he in
/-- The first norm of the frame arrays on the leaf is `‖dv‖₂ + ‖w‖₂`. -/
theorem leafOne_eq {φ : M → ℂ} (h : SmoothParts I φ) :
    eLpNorm (spatialD C φ ∘ j) 2 (leafVolume (leafForm G j)) +
      eLpNorm (partialD C φ 0 ∘ j) 2 (leafVolume (leafForm G j)) =
        leafOne g (φ ∘ j) (partialD C φ 0 ∘ j) := by
  rw [leafOne,← hg]
  exact congrArg (· + _) ((eLpNorm_norm _).symm.trans
    (congrArg (fun F => eLpNorm F 2 _) (funext (leaf_spatial C L h))))

omit hu he in
/-- The second norm of the frame arrays on the leaf is `‖∇²v‖₂ + ‖dw‖₂`. -/
theorem leafTwo_eq {φ : M → ℂ} (h : SmoothParts I φ) :
    eLpNorm (hessianD C φ ∘ j) 2 (leafVolume (leafForm G j)) +
      eLpNorm (spatialD C (partialD C φ 0) ∘ j) 2 (leafVolume (leafForm G j)) =
        leafTwo g (φ ∘ j) (partialD C φ 0 ∘ j) := by
  rw [leafTwo,← hg]
  exact congrArg₂ (· + ·)
    ((eLpNorm_norm _).symm.trans (congrArg (fun F => eLpNorm F 2 _)
      (funext (leaf_hessian C L h))))
    ((eLpNorm_norm _).symm.trans (congrArg (fun F => eLpNorm F 2 _)
      (funext (leaf_spatial C L (h.derivative C 0)))))

/-- Lemma `st:wave:cap-trace` on a leaf with Cartesian labels and one class f. -/
theorem level_trace (hf : Annular f) {c : ℝ≥0} {y : Energy}
    (hy : CapBounded g σ (capPhase u j) f c y) :
    let v := wave u f ∘ j
    let w := partialD C (wave u f) 0 ∘ j
    (v = capFactor • position (capPhase u j) f ∧ w = capFactor • velocity g σ (capPhase u j) f) ∧
    (((capFactor : ℂ) • y).fst.value =ᵐ[volume] v ∧ ((capFactor : ℂ) • y).snd =ᵐ[volume] w) ∧
    TraceClasses v w ∧
    leafOne g v w ≤ capConstant c * spectralNorm (radialPower 1 f) ∧
    leafTwo g v w ≤ capConstant c * spectralNorm (radialPower 2 f) := by
  intro v w
  have hp := wave_parts hu hf
  have e₁ : v = capFactor • position (capPhase u j) f := position_trace u j f
  have e₂ : w = capFactor • velocity g σ (capPhase u j) f := velocity_trace C L hg hu he hf
  have hc : capFactor ≠ 0 := capFactor_pos.ne'
  have i₁ : position (capPhase u j) f = capFactor⁻¹ • v := by rw [e₁,inv_smul_smul₀ hc]
  have i₂ : velocity g σ (capPhase u j) f = capFactor⁻¹ • w := by rw [e₂,inv_smul_smul₀ hc]
  have hv : ContDiff ℝ ∞ (position (capPhase u j) f) :=
    i₁ ▸ (leaf_smooth L hp).const_smul capFactor⁻¹
  have hw : ContDiff ℝ ∞ (velocity g σ (capPhase u j) f) :=
    i₂ ▸ (leaf_smooth L (hp.derivative C 0)).const_smul capFactor⁻¹
  have hm : Initial.Inversion.Metric g := leaf_matrix C L hg
  have hK (N : ℝ≥0∞) : ENNReal.ofReal capFactor * (c * N) = capConstant c * N := by
    rw [capConstant,ENNReal.coe_mul,mul_assoc]
    rfl
  have hD : D y < ⊤ := (le_max_left _ _).trans_lt (hy.second.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (radial_finite hf 2)))
  refine ⟨⟨e₁,e₂⟩,?_,?_,?_,?_⟩
  · rw [e₁,e₂]
    exact class_smul capFactor y hy.position hy.velocity
  · rw [e₁,e₂]
    exact (classes_of_finite hv hw hy.position hy.velocity hD).smul capFactor
  · rw [e₁,e₂,leafOne_smul hv g capFactor_pos.le,← hK]
    refine mul_le_mul_right ?_ _
    rw [leafOne,← metric_energy_eq hv hy.position hy.velocity hm]
    exact (le_max_right _ _).trans hy.first
  · rw [e₁,e₂,leafTwo_smul hv g hw capFactor_pos.le,← hK]
    exact mul_le_mul_right ((metric_second_bounds hv hw hy.position hy.velocity hm).trans
      ((le_max_right _ _).trans hy.second)) _

end Level

end Curvature.Strichartz.CapTrace
