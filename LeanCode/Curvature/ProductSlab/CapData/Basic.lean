import Curvature.ProductSlab.CapData.Norms
import Curvature.ProductSlab.Impulse.Data
import Curvature.ProductSlab.Impulse.ShortData
import Curvature.Strichartz.FixedFace.Annular

/-!
# Core data for the retained-phase cap maps

Definition `st:fm161-3:cap-data`. The data consist of fixed-face data on `[0,S]`, a separable Banach
space of spectral pairs with the norm `‖λh‖₂ + η‖dv_h‖_{2,0}`, an isomorphism `A(0)` onto the
completed graph space which is the pair `(Ph,TPh)(0)` on the smooth annular core, and a bound α of
the classical residual `□Ph` on the core. The lapse gradient is bounded by the coefficient bound of
the fixed-face data, so the product with its phases is a slab of the impulse construction.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Angular.Frequency (Sign)
open Impulse (CapNorm ShortChart SmoothPair capOpNorm component halfWave spectralCore
  spectralWeight)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Graph HomOne graphConstant leafVolume length sizeTwo sizeZ)
open Restart.Completed.Annular (waveIntegral waveIntegral_eq)
open Strichartz (Coefficients boxD partialD spatialD)
open Strichartz.FixedFace (WaveData fullCoefficientSize initial jointPhase window_ae)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ}

section Lapse

/-- `|dn| = n|a|` for `a = d log n`. -/
theorem lapse_gradLen (D : Framed S) (W : Window S) (q : W.J × Space) :
    gradLen (D.setting W) (D.n W) q = |D.n W q| * lapseLen (D.setting W) q := by
  have h (i : Fin 3) : (D.setting W).d (D.n W) q i = D.n W q * (D.setting W).a i q :=
    (D.setting W).d_lapse i q
  change √(∑ i, (D.setting W).d (D.n W) q i ^ 2) = |D.n W q| * √(∑ i, (D.setting W).a i q ^ 2)
  simp only [h,mul_pow]
  rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

/-- The coefficient bound of the fixed-face data gives `‖dn‖_{L^∞L³(dμ)} ≤ KMε`. -/
theorem lapse_slope (h : WaveData D Λ K ε M η) :
    h.cut.whole.slope ≤ ENNReal.ofReal (K * (M * ε)) := by
  refine le_trans ?_ h.coefficients
  have h₁ : ∀ᵐ t ∂stripTime 0 S,
      eLpNorm (fun x => h.cut.whole.gradLength h.cut.whole.n (t,x)) 3
        (leafVolume fun x => h.cut.whole.leaf (t,x)) ≤ fullCoefficientSize D.toFramed D.full := by
    refine window_ae (W := D.full) ?_
    filter_upwards [ae_le_eLpNormEssSup (μ := D.full.dt)
      (f := fun r => D.norm D.full 3 (lapseLen (D.setting D.full)) r +
        D.norm D.full ⊤ (lapseLen (D.setting D.full)) r)] with t ht
    have hl : (fun x => h.cut.whole.leaf (t.val,x)) = D.form D.full t :=
      funext fun x => (h.cut.whole_leaf (t.val,x)).trans (congrFun (D.leaf_eq D.full t) x)
    have hg (x : Space) : h.cut.whole.gradLength h.cut.whole.n (t.val,x) =
        gradLen (D.setting D.full) (D.n D.full) (t,x) := by
      refine Eq.trans ?_ (D.gradLen_slice D.full (D.n_smooth D.full) t x).symm
      rw [NormalMetric.gradLength,congrFun hl x]
      exact congrArg (length _) (congrArg (fun f : Space → ℝ => fderiv ℝ f x)
        (funext fun y => D.lapseAt_eq D.full (t,y)))
    have h₂ : eLpNorm (fun x => h.cut.whole.gradLength h.cut.whole.n (t.val,x)) 3
        (leafVolume fun x => h.cut.whole.leaf (t.val,x)) ≤
          D.norm D.full 3 (lapseLen (D.setting D.full)) t := by
      rw [hl,D.volume_form D.full t]
      refine eLpNorm_mono_real fun x => ?_
      rw [hg,lapse_gradLen]
      refine (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).trans_le ?_
      obtain ⟨a,b⟩ := h.cut.lapse (t,x)
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (abs_le.mpr ⟨by linarith,b⟩)
    refine h₂.trans (le_self_add.trans (ht.trans ?_))
    unfold fullCoefficientSize
    exact le_add_self.trans le_self_add
  exact essSup_le_of_ae_le _ h₁

/-- The product of the fixed-face data with its phases satisfies the geometric conditions of the
impulse construction, with `N = KMε`. -/
theorem shortChart (h : WaveData D Λ K ε M η) : ShortChart D Λ K ε M η (K * (M * ε)) :=
  ⟨h.chart,h.weight_pos,h.joint,mul_nonneg (zero_le_one.trans h.cut.one_le)
    (mul_nonneg (zero_le_one.trans h.one_le_M) h.eps_nonneg),lapse_slope h⟩

end Lapse

section Definition

/-- The constant `C_U = 3C_f` with `C_f = 100·10⁴K²`. -/
def cauchyConstant (K : ℝ) : ℝ := 3 * chartConstant K

theorem one_le_cauchy (hK : 1 ≤ K) : 1 ≤ cauchyConstant K := by
  have := one_le_chartConstant hK
  rw [cauchyConstant]
  linarith

/-- The cap norm `‖(v,w)‖_{*,t} = ‖∇²v‖_{2,t} + ‖dw‖_{2,t} + η‖dv‖_{2,t}` over a common chart. -/
def CommonChart.cap {W : Window S} (hc : CommonChart D W Λ K ε M η) (t : Icc W.a W.b) :
    Seminorm ℂ (Graph (chartWeight η)) :=
  capNorm ⟨Λ,_,hc.sliceMetric t.2⟩

/-- The half-wave `Ph = ∑_σ S_σ(λ⁻¹h_σ)` on the product is the sum of the two phase integrals. -/
theorem halfWave_incl (D : Data S) (f : Space → ℂ × ℂ) (q : D.full.J × Space) :
    halfWave D.phaseAt f (incl q) = ∑ σ, Strichartz.wave (jointPhase D σ)
      (fun ξ => (‖ξ‖:ℂ)⁻¹ * component (f ξ) σ) q := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Strichartz.wave,← waveIntegral_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [D.phaseAt_incl,jointPhase]

/-- Definition `st:fm161-3:cap-data`, core data for the retained-phase cap maps over the fixed-face
data h. The space X consists of classes of spectral pairs with the pointwise linear operations, the
smooth pairs with compact support away from the origin are dense, and `A(0)` is an isomorphism onto
the completed graph space with `‖k‖ = ‖λk‖₂ + η‖dv_k‖_{2,0}`. On smooth pairs `A(0)` is the Cauchy
pair of the half-wave P and the classical residual `□Pf` is bounded in `Ḣ¹` with the constant α. -/
structure CoreData (h : WaveData D Λ K ε M η) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [SeparableSpace X] where
  /-- The realization of X by classes of spectral pairs. -/
  spectral : X →ₗ[ℂ] Coefficients
  spectral_injective : Function.Injective spectral
  A₀ : X ≃L[ℂ] Graph (chartWeight η)
  norm_eq : ∀ k, ENNReal.ofReal ‖k‖ = spectralWeight (spectral k) +
    ENNReal.ofReal η * sizeZ (D.leaf 0) (Graph.position (A₀ k))
  core_mem : ∀ f, SmoothPair f → ∃ k, spectral k =ᵐ[volume] f
  core_dense : Dense (spectralCore spectral)
  core_initial : ∀ k f, SmoothPair f → spectral k =ᵐ[volume] f →
    ((Graph.position (A₀ k)).value : Space → ℂ) =ᵐ[volume]
        (fun x => halfWave D.phaseAt f (0,x)) ∧
      ((Graph.velocity (A₀ k)).value : Space → ℂ) =ᵐ[volume] fun x =>
        partialD (D.setting D.full) (halfWave D.phaseAt f ∘ incl) 0 (initial D.toFramed,x)
  α : ℝ
  α_nonneg : 0 ≤ α
  residual : ∀ k f, SmoothPair f → spectral k =ᵐ[volume] f →
    MemLp (boxD (D.setting D.full) (halfWave D.phaseAt f ∘ incl)) 2 (D.vol D.full) ∧
      D.total D.full 2 (herm (gradLen (D.setting D.full))
          (boxD (D.setting D.full) (halfWave D.phaseAt f ∘ incl))) ≤
        ENNReal.ofReal α * spectralWeight (spectral k)

variable {h : WaveData D Λ K ε M η} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] [SeparableSpace X]

/-- The constant `C_I' = ‖A(0)⁻¹‖` from the cap norm at zero to X. -/
def CoreData.C_I (P : CoreData h X) : ℝ :=
  capOpNorm (h.chart.cap ⟨0,left_mem_Icc.mpr D.pos.le⟩)
    (P.A₀.symm : Graph (chartWeight η) →L[ℂ] X)

theorem CoreData.dominated (P : CoreData h X) (k : X) :
    spectralWeight (P.spectral k) ≤ ENNReal.ofReal ‖k‖ :=
  le_self_add.trans_eq (P.norm_eq k).symm

end Definition
end Curvature.ProductSlab
