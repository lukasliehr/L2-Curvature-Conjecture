import Curvature.LeafHessian.Frame

/-!
# Weak equations of smooth scalar entries

Lemma `st:fd158-1:weak-equation`. On a Riemannian three-manifold without boundary the pointwise
equation `Δ_g w = G + ∑ e_l G_l` in a smooth orthonormal frame is integrated against compactly
supported smooth functions. Integration by parts along `e_l` gives the divergence of `e_l`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab.WeakEquation

open Green (pair)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse (Frame LeafEquation)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} (F : Frame g) (hg : IsRiemannian I g) {w G φ : M → ℝ}
    {G₂ : Fin 3 → M → ℝ}

/-- The gradient of a smooth function is its weak gradient: it satisfies the divergence identity
for all compactly supported smooth fields and is the weak differential in every chart. -/
theorem weak_gradient (hw : ContMDiff I ℝ₀ ∞ w) :
    Green.WeakDifferential hg univ w (mvfderiv I w) ∧
    ∀ U : ∀ x : M, TangentSpace I x, ContMDiff I (I).tangent ∞ (T% U) →
      IsCompact (vectorSupport U) →
      Integrable (fun x => w x * hg.divergence U x) (volumeMeasure hg) ∧
      Integrable (fun x => g x (gradient I g w x) (U x)) (volumeMeasure hg) ∧
      ∫ x, w x * hg.divergence U x ∂volumeMeasure hg =
        -∫ x, g x (gradient I g w x) (U x) ∂volumeMeasure hg := by
  refine ⟨LeafHessian.classical_differential hg hw,fun U hU hK => ?_⟩
  have h := hg.toSmoothMetric.global_parts b₃ (hU.of_le (by simp)) (hw.of_le (by simp))
    (hK.inter_left (isClosed_tsupport w))
  have he : (fun x => mvfderiv I w x (U x)) = fun x => g x (gradient I g w x) (U x) :=
    funext fun x => (hg.toSmoothMetric.gradient_pairing w x (U x)).symm
  rwa [he] at h

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
include hg in
/-- The length of the gradient is the length of the frame derivatives. -/
theorem gradient_length (w : M → ℝ) (x : M) :
    √(g x (gradient I g w x) (gradient I g w x)) = √(∑ l, mvfderiv I w x (F.e x l) ^ 2) := by
  refine (Green.covectorLength_eq hg (mvfderiv I w) x).symm.trans ?_
  rw [← Real.sqrt_sq (LeafInverse.Frame.length_nonneg (g := g) (mvfderiv I w) x),F.length_sq hg]
  rfl

/-- The pointwise equation is the weak leaf equation with the frame input `(G_l)`. -/
theorem leaf_equation (hw : ContMDiff I ℝ₀ ∞ w) (hG : ContMDiff I ℝ₀ ∞ G)
    (hG₂ : ∀ l, ContMDiff I ℝ₀ ∞ (G₂ l))
    (he : ∀ x, laplacian hg w x = G x + ∑ l, mvfderiv I (G₂ l) x (F.e x l)) :
    LeafEquation F hg 1 (mvfderiv I w) G fun x => WithLp.toLp 2 fun l => G₂ l x :=
  (LeafInverse.leafEquation_one_iff F hg (B := fun x => WithLp.toLp 2 fun l => G₂ l x)
    hG₂ hw hG.continuous).mpr he

/-- **Lemma** `st:fd158-1:weak-equation`. -/
theorem weak_equation (hw : ContMDiff I ℝ₀ ∞ w) (hG : ContMDiff I ℝ₀ ∞ G)
    (hG₂ : ∀ l, ContMDiff I ℝ₀ ∞ (G₂ l))
    (he : ∀ x, laplacian hg w x = G x + ∑ l, mvfderiv I (G₂ l) x (F.e x l)) :
    Green.WeakDifferential hg univ w (mvfderiv I w) ∧
    (∀ x, √(g x (gradient I g w x) (gradient I g w x)) =
      √(∑ l, mvfderiv I w x (F.e x l) ^ 2)) ∧
    ∀ φ : M → ℝ, ContMDiff I ℝ₀ ∞ φ → HasCompactSupport φ →
      Integrable (pair g (mvfderiv I w) (mvfderiv I φ)) (volumeMeasure hg) ∧
      Integrable (fun x => G x * φ x) (volumeMeasure hg) ∧
      (∀ l, Integrable (fun x => G₂ l x * (mvfderiv I φ x (F.e x l) +
        φ x * hg.divergence (fun x => F.e x l) x)) (volumeMeasure hg)) ∧
      ∫ x, pair g (mvfderiv I w) (mvfderiv I φ) x ∂volumeMeasure hg =
        -∫ x, G x * φ x ∂volumeMeasure hg + ∑ l, ∫ x, G₂ l x * (mvfderiv I φ x (F.e x l) +
          φ x * hg.divergence (fun x => F.e x l) x) ∂volumeMeasure hg := by
  refine ⟨(weak_gradient hg hw).1,gradient_length F hg w,fun φ hφ hk => ?_⟩
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  have hd (l : Fin 3) : Continuous fun x => mvfderiv I φ x (F.e x l) :=
    vector_action_continuous (F.regular_one l) (hφ.of_le (by simp))
  have hdk (l : Fin 3) : HasCompactSupport fun x => mvfderiv I φ x (F.e x l) :=
    HasCompactSupport.of_support_subset_isCompact hk fun x hx =>
      (vector_action_support (V := fun x => F.e x l) hx).1
  have hc (l : Fin 3) : Continuous (F.trace hg l) := F.trace_continuous hg l
  have i₁ (l : Fin 3) : Integrable (fun x => G₂ l x * mvfderiv I φ x (F.e x l))
      (volumeMeasure hg) :=
    ((hG₂ l).continuous.mul (hd l)).integrable_of_hasCompactSupport (hdk l).mul_left
  have i₂ (l : Fin 3) : Integrable (fun x => G₂ l x * (φ x * F.trace hg l x))
      (volumeMeasure hg) :=
    ((hG₂ l).continuous.mul (hφ.continuous.mul (hc l))).integrable_of_hasCompactSupport
      hk.mul_right.mul_left
  have i₀ : Integrable (fun x => G x * φ x) (volumeMeasure hg) :=
    (hG.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hk.mul_left
  have i₃ (l : Fin 3) : Integrable (fun x => G₂ l x * (mvfderiv I φ x (F.e x l) +
      φ x * F.trace hg l x)) (volumeMeasure hg) := by
    simp only [mul_add]
    exact (i₁ l).add (i₂ l)
  have hp : (fun x => mvfderiv I φ x (gradient I g w x)) =
      pair g (mvfderiv I w) (mvfderiv I φ) := funext fun x => Green.pair_symm hg _ _ x
  have ip : Integrable (pair g (mvfderiv I w) (mvfderiv I φ)) (volumeMeasure hg) := by
    rw [← hp]
    exact (vector_action_continuous ((ReferenceLapse.gradient_field hg hw).of_le (by simp))
      (hφ.of_le (by simp))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hk fun x hx =>
          (vector_action_support (V := gradient I g w) hx).1)
  refine ⟨ip,i₀,i₃,?_⟩
  refine (leaf_equation F hg hw hG hG₂ he φ ((Green.test_univ φ).mpr ⟨hφ,hk⟩)).trans ?_
  have h₁ : (fun x => (G x - 1 * ∑ l, F.trace hg l x * G₂ l x) * φ x) =
      fun x => G x * φ x - ∑ l, G₂ l x * (φ x * F.trace hg l x) := by
    funext x
    rw [one_mul,sub_mul,Finset.sum_mul]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun l _ => by ring)
  have h₂ (l : Fin 3) : ∫ x, G₂ l x * (mvfderiv I φ x (F.e x l) + φ x * F.trace hg l x)
      ∂volumeMeasure hg = (∫ x, G₂ l x * mvfderiv I φ x (F.e x l) ∂volumeMeasure hg) +
        ∫ x, G₂ l x * (φ x * F.trace hg l x) ∂volumeMeasure hg := by
    simp only [mul_add]
    exact integral_add (i₁ l) (i₂ l)
  change -(∫ x, (G x - 1 * ∑ l, F.trace hg l x * G₂ l x) * φ x ∂volumeMeasure hg) +
    ∫ x, ∑ l, G₂ l x * mvfderiv I φ x (F.e x l) ∂volumeMeasure hg = -_ +
      ∑ l, ∫ x, G₂ l x * (mvfderiv I φ x (F.e x l) + φ x * F.trace hg l x) ∂volumeMeasure hg
  rw [h₁,integral_sub i₀ (integrable_finsetSum _ fun l _ => i₂ l),
    integral_finsetSum _ fun l _ => i₂ l,integral_finsetSum _ fun l _ => i₁ l,
    Finset.sum_congr rfl fun l _ => h₂ l,Finset.sum_add_distrib]
  ring

end Curvature.ProductSlab.WeakEquation
