import Curvature.ProductSlab.Impulse.Integrated
import Curvature.ProductSlab.Impulse.SourceWindow

/-!
# Spectral coefficients of a source

For `st:fd161-2:spectral-impulses`. The operators `w ↦ A(t)⁻¹(0,-n(t)w)` on the homogeneous space
are uniformly bounded with continuous orbits. A strongly measurable curve g of sources thus has the
strongly measurable coefficients `h_s(g) = A(s)⁻¹(0,-n(s)g(s))` with the cap pair `(0,-n(s)g(s))`.
On the slices the weak product rule and Hölder's inequality bound the gradient of `n(t)w`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Chart (Form)
open Restart.Completed (HomOne Graph Elliptic leafVolume leafVolume_ac length pair inv cov cov_apply
  arr apply_eq_sum)
open Sobolev (axis)

section General

variable {T Y Z : Type*} [TopologicalSpace T] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A bounded family of operators with continuous orbits maps continuous curves to continuous
curves. -/
theorem strong_comp {L : T → Y →L[ℂ] Z} {y : T → Y} {C : ℝ} (hL : ∀ t, ‖L t‖ ≤ C)
    (hc : ∀ y, Continuous fun t => L t y) (hy : Continuous y) : Continuous fun t => L t (y t) := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  have h₁ : Tendsto (fun t => C * ‖y t - y t₀‖) (𝓝 t₀) (𝓝 0) := by
    have h := ((hy.tendsto t₀).sub_const (y t₀)).norm.const_mul C
    rwa [sub_self,norm_zero,mul_zero] at h
  have h₂ : Tendsto (fun t => L t (y t - y t₀)) (𝓝 t₀) (𝓝 0) :=
    squeeze_zero_norm (fun t => (L t).le_of_opNorm_le (hL t) _) h₁
  have h₃ := h₂.add ((hc (y t₀)).tendsto t₀)
  rw [zero_add] at h₃
  refine h₃.congr fun t => ?_
  rw [← map_add,sub_add_cancel]

end General

namespace Data

variable {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Data G η X)

/-- The operator `w ↦ A(t)⁻¹(0,-n(t)w)` from the homogeneous space to the coefficients. -/
def coefficient (t : Icc (0:ℝ) S) : HomOne →L[ℂ] X :=
  (D.A t).inverse.comp ((velocityPair η).toContinuousLinearMap.comp
    (-(multiply ℂ ℂ fun x => G.n (t,x))))

theorem coefficient_apply (t : Icc (0:ℝ) S) (w : HomOne) : D.coefficient t w =
    (D.A t).inverse (velocityPair η (-(multiply ℂ ℂ (fun x => G.n (t,x)) w))) := rfl

/-- The cap pair of the coefficient is `(0,-n(t)w)`. -/
theorem coefficient_cap (t : Icc (0:ℝ) S) (w : HomOne) : D.A t (D.coefficient t w) =
    velocityPair η (-(multiply ℂ ℂ (fun x => G.n (t,x)) w)) :=
  (D.inverse.1 t).self_apply_inverse _

/-- The common bound of the operators. -/
def coefficientBound : ℝ :=
  2 * D.M * D.C_I * D.C_U * (1 + 4 * (lapseSlope G.n S).toReal)

theorem coefficient_norm (t : Icc (0:ℝ) S) : ‖D.coefficient t‖ ≤ D.coefficientBound := by
  have h₁ := D.inverse.2.2.1 t
  have h₂ : ‖-(multiply ℂ ℂ fun x => G.n (t,x))‖ ≤ 1 + 4 * (lapseSlope G.n S).toReal := by
    rw [norm_neg]
    exact G.lapse_mul.norm_le t.2
  have h₀ : 0 ≤ 2 * D.M * D.C_I * D.C_U := (norm_nonneg (D.A t).inverse).trans h₁
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h₀
    ((norm_nonneg (-(multiply ℂ ℂ fun x => G.n (t,x)))).trans h₂)) fun w => ?_
  rw [coefficientBound,mul_assoc]
  refine ((D.A t).inverse.le_of_opNorm_le h₁ _).trans (mul_le_mul_of_nonneg_left ?_ h₀)
  refine ((velocityPair η).norm_map _).trans_le ?_
  exact ContinuousLinearMap.le_of_opNorm_le _ h₂ w

theorem coefficient_continuous (w : HomOne) : Continuous fun t => D.coefficient t w := by
  refine strong_comp (L := fun t => (D.A t).inverse)
    (y := fun t : Icc (0:ℝ) S => velocityPair η (-(multiply ℂ ℂ (fun x => G.n (t,x)) w)))
    D.inverse.2.2.1 D.inverse.2.2.2 ((velocityPair η).continuous.comp ?_)
  exact (continuousOn_iff_continuous_restrict.mp (G.lapse_mul.continuousOn (𝕜 := ℂ) w)).neg

/-- The coefficients `h_s(g) = A(s)⁻¹(0,-n(s)g(s))` of a curve of sources. Outside `[0,S]` the
operators are the ones of the nearest cap. -/
def birth (g : ℝ → HomOne) (s : ℝ) : X := D.coefficient (clamp G.lt s) (g s)

variable {g : ℝ → HomOne}

theorem birth_of {s : ℝ} (hs : s ∈ Icc 0 S) : D.birth g s = D.coefficient ⟨s,hs⟩ (g s) :=
  congrArg (fun t => D.coefficient t (g s)) (projIcc_of_mem G.lt.le hs)

/-- A strongly measurable curve of sources has strongly measurable coefficients. -/
theorem birth_measurable (hg : StronglyMeasurable g) : StronglyMeasurable (D.birth g) :=
  moving_map D.coefficient_continuous (clamp_continuous G.lt).measurable hg

theorem birth_ae {μ : Measure ℝ} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (D.birth g) μ :=
  moving_map_ae D.coefficient_continuous (clamp_continuous G.lt).measurable hg

/-- The uncut pair at the birth s is `(0,-n(s)g(s))`, for every `s ∈ [0,S]`. -/
theorem birth_cap {s : ℝ} (hs : s ∈ Icc 0 S) : D.A (clamp G.lt s) (D.birth g s) =
    velocityPair η (-(multiply ℂ ℂ (fun x => G.n (s,x)) (g s))) := by
  rw [birth,D.coefficient_cap,clamp_mem G.lt hs]

theorem birth_norm (s : ℝ) : ‖D.birth g s‖ ≤ D.coefficientBound * ‖g s‖ :=
  (D.coefficient _).le_of_opNorm_le (D.coefficient_norm _) _

theorem birth_integrable {μ : Measure ℝ} (hg : Integrable g μ) : Integrable (D.birth g) μ :=
  (hg.norm.const_mul D.coefficientBound).mono' (D.birth_ae hg.1) (.of_forall D.birth_norm)

theorem birth_congr {μ : Measure ℝ} {g' : ℝ → HomOne} (h : g =ᵐ[μ] g') :
    D.birth g =ᵐ[μ] D.birth g' := by
  filter_upwards [h] with s hs
  rw [birth,birth,hs]

end Data

section Slices

theorem cov_spread (L : Space →L[ℝ] ℝ) (z : ℂ) : cov (spread (arr L) z) = L.smulRight z := by
  ext v
  rw [cov_apply,ContinuousLinearMap.smulRight_apply,apply_eq_sum L v,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul,mul_smul]
  rfl

theorem length_smulRight (B : Form Space) (L : Space →L[ℝ] ℝ) (z : ℂ) :
    length B (L.smulRight z) = length B L * ‖z‖ := by
  have h : pair B (L.smulRight z) (L.smulRight z) = pair B L L * ‖z‖ ^ 2 := by
    rw [pair,pair,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smulRight_apply,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    change _ = inv B i j * (L (axis j) * L (axis i)) * ‖z‖ ^ 2
    ring
  rw [length,length,h,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

variable {B : Space → Form Space} {lam : ℝ}

/-- The gradient `m∂u + ∂m u` on one slice, for representatives. -/
theorem product_size (h : ∀ x, Elliptic (B x) lam) (hB : Chart.IsMetricOn B univ) {m : Space → ℝ}
    (hm : Multiplier m) {u : Space → ℂ} {U : Space → Sobolev.Gradient 3 ℂ}
    (hu : AEStronglyMeasurable u (leafVolume B)) (hU : AEStronglyMeasurable U (leafVolume B)) :
    eLpNorm (fun x => length (B x) (cov (productGradient m u U x))) 2 (leafVolume B) ≤
      eLpNorm (fun x => length (B x) (cov (U x))) 2 (leafVolume B) +
        eLpNorm (fun x => length (B x) (fderiv ℝ m x)) 3 (leafVolume B) *
          eLpNorm u 6 (leafVolume B) := by
  have h₁ : AEStronglyMeasurable (fun x => length (B x) (cov (U x))) (leafVolume B) :=
    length_measurable hB (cov.continuous.comp_aestronglyMeasurable hU)
  have h₂ : AEStronglyMeasurable (fun x => length (B x) (fderiv ℝ m x)) (leafVolume B) :=
    length_measurable hB (hm.smooth.continuous_fderiv (by simp)).aestronglyMeasurable
  have hb : eLpNorm (fun x => length (B x) (fderiv ℝ m x) * ‖u x‖) 2 (leafVolume B) ≤
      eLpNorm (fun x => length (B x) (fderiv ℝ m x)) 3 (leafVolume B) *
        eLpNorm u 6 (leafVolume B) := by
    have he : (2:ℝ≥0∞)⁻¹ = 3⁻¹ + 6⁻¹ := triple.inv_add_inv_eq_inv.symm
    have hh := Restart.Completed.Background.holder_extended (E := ℝ) (p := 2) (q := 3) (r := 6) he
      h₂ hu.norm
    rwa [eLpNorm_norm] at hh
  refine le_trans ?_ (add_le_add_right hb _)
  refine le_trans ?_ (eLpNorm_add_le h₁ (h₂.mul hu.norm) one_le_two)
  refine eLpNorm_mono fun x => ?_
  have hp := (h x).positive
  have h₀ (U : Space →L[ℝ] ℂ) : 0 ≤ length (B x) U := Real.sqrt_nonneg _
  have h₀' : 0 ≤ length (B x) (fderiv ℝ m x) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (h₀ _),Pi.add_apply,
    Real.norm_of_nonneg (add_nonneg (h₀ _) (mul_nonneg h₀' (norm_nonneg _))),productGradient,
    map_add,map_smul,cov_spread]
  refine (hp.length_add_le _ _).trans (add_le_add ?_ (length_smulRight _ _ _).le)
  have hs : length (B x) (m x • cov (U x)) = |m x| * length (B x) (cov (U x)) := by
    obtain ⟨b,hb⟩ := hp.exists_frame
    rw [Restart.Completed.length_values hb,Restart.Completed.length_values hb,map_smul,norm_smul,
      Real.norm_eq_abs]
  rw [hs]
  exact mul_le_of_le_one_left (h₀ _) (hm.bound x)

/-- The gradient norm of the product of a class with a multiplier on one slice. -/
theorem multiply_size (h : ∀ x, Elliptic (B x) lam) (hB : Chart.IsMetricOn B univ)
    {m : Space → ℝ} (hm : Multiplier m) (w : HomOne) :
    gradientSize B (multiply ℂ ℂ m w) ≤ gradientSize B w +
      eLpNorm (fun x => length (B x) (fderiv ℝ m x)) 3 (leafVolume B) * valueSize B w := by
  have hw : AEStronglyMeasurable w.value (leafVolume B) :=
    (Lp.aestronglyMeasurable _).mono_ac leafVolume_ac
  have hW : AEStronglyMeasurable w.gradient (leafVolume B) :=
    (Lp.aestronglyMeasurable _).mono_ac leafVolume_ac
  have he : (fun x => length (B x) (cov ((multiply ℂ ℂ m w).gradient x))) =ᵐ[leafVolume B]
      fun x => length (B x) (cov (productGradient m w.value w.gradient x)) := by
    filter_upwards [leafVolume_ac.ae_le (multiply_gradient hm w)] with x hx
    rw [hx]
  exact (eLpNorm_congr_ae he).trans_le (product_size h hB hm hw hW)

end Slices

end Curvature.ProductSlab.Impulse
