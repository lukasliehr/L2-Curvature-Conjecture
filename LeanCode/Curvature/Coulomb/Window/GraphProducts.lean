import Curvature.Coulomb.Window.Graph
import Curvature.Sobolev.ComplexTests

/-!
# Products, tests and the divergence on `H¹`

For Lemmas `st:fd043-1:window-spaces` and `st:fd043-1:window-implicit`. Multiplication by a
bounded `C¹` field is a bounded bilinear map on `H¹`, with the Leibniz rule for the weak gradient
when the field is smooth. Compactly supported smooth functions are dense. The weak divergence of
a one-form of class `H¹` is a bounded operator into `L²`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology BoundedContinuousFunction Distributions
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window

open Connection.Buffer (H Cb zero)
open Elliptic (H1 Form L2Field WeakGradient Test)
open Sobolev (axis HasWeakDeriv testD classicalGradient)
open Weighted (X)

section Leibniz

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {Ω : Opens X} {v : X} {f g : X → F} {φ : X → E}

/-- The Leibniz rule for a bilinear product with a smooth factor. -/
theorem product_weak (B : E →L[ℝ] F →L[ℝ] G) (hφ : ContDiff ℝ ∞ φ)
    (h : HasWeakDeriv volume Ω [v] f g) :
    HasWeakDeriv volume Ω [v] (fun x => B (φ x) (f x))
      (fun x => B (fderiv ℝ φ x v) (f x) + B (φ x) (g x)) := by
  let b := Module.finBasis ℝ E
  let c (a : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord a)
  have hb (e : E) (w : F) : B e w = ∑ a, c a e • B (b a) w := by
    conv_lhs => rw [← b.sum_repr e]
    rw [map_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
  have hc (a) (x : X) : fderiv ℝ (fun x => c a (φ x)) x v = c a (fderiv ℝ φ x v) :=
    DFunLike.congr_fun ((c a).hasFDerivAt.comp x
      (hφ.differentiable (by simp) x).hasFDerivAt).fderiv v
  have hs := HasWeakDeriv.finset_sum Finset.univ fun a _ =>
    (h.postcomp (B (b a))).mul_cutoff ((c a).contDiff.comp hφ).contDiffOn
  refine hs.congr (.of_eq ?_) (.of_eq ?_)
  · funext x
    exact (hb _ _).symm
  · funext x
    rw [hb (fderiv ℝ φ x v), hb (φ x), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.comp_apply, Function.comp_apply, add_comm]
    exact congrArg (fun r : ℝ => r • B (b a) (f x) + c a (φ x) • B (b a) (g x)) (hc a x)

end Leibniz

section Product

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Multiplication of a function of class `H¹` by a bounded `C¹` field. -/
def mulH (B : E →L[ℝ] F →L[ℝ] G) : Cb 1 E →L[ℝ] H1 ℝ F →L[ℝ] H1 ℝ G :=
  (((graphEquiv F).arrowCongr (graphEquiv G) :
    (H 1 F →L[ℝ] H 1 G) ≃L[ℝ] (H1 ℝ F →L[ℝ] H1 ℝ G)) :
      (H 1 F →L[ℝ] H 1 G) →L[ℝ] (H1 ℝ F →L[ℝ] H1 ℝ G)).comp (H.multiply 1 B)

variable (B : E →L[ℝ] F →L[ℝ] G) (u : Cb 1 E) (h : H1 ℝ F)

theorem mulH_apply : mulH B u h = graphEquiv G (H.multiply 1 B u ((graphEquiv F).symm h)) := rfl

theorem value_mulH : ⇑(mulH B u h).value =ᵐ[volume] fun x => B (Cb.field u x) (h.value x) := by
  rw [mulH_apply, graphEquiv_value]
  refine (H.multiply_ae B u _).trans ?_
  rw [graphEquiv_symm_value]

/-- The weak gradient of a product is determined by its values. -/
theorem gradient_product [FiniteDimensional ℝ E] (B : E →L[ℝ] F →L[ℝ] G) {φ : X → E}
    (hφ : ContDiff ℝ ∞ φ) (h : H1 ℝ F) (p : H1 ℝ G)
    (hp : ⇑p.value =ᵐ[volume] fun x => B (φ x) (h.value x)) :
    ⇑p.gradient =ᵐ[volume] fun x => WithLp.toLp 2 fun i =>
      B (fderiv ℝ φ x (axis i)) (h.value x) + B (φ x) (h.gradient x i) := by
  have hi (i : Fin 3) : ∀ᵐ x, p.gradient x i =
      B (fderiv ℝ φ x (axis i)) (h.value x) + B (φ x) (h.gradient x i) := by
    have he := ((p.weak.2 i).congr (ae_restrict_of_ae hp) EventuallyEq.rfl).unique
      (product_weak B hφ (h.weak.2 i))
    rwa [show ((⊤ : Opens X) : Set X) = univ from rfl, Measure.restrict_univ] at he
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact PiLp.ext hx

theorem gradient_mulH [FiniteDimensional ℝ E] (hu : ContDiff ℝ ∞ (Cb.field u)) :
    ⇑(mulH B u h).gradient =ᵐ[volume] fun x => WithLp.toLp 2 fun i =>
      B (fderiv ℝ (Cb.field u) x (axis i)) (h.value x) + B (Cb.field u x) (h.gradient x i) :=
  gradient_product B hu h _ (value_mulH B u h)

end Product

section Tests

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A compactly supported smooth function as an element of `H¹`. -/
def testH {φ : X → W} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : H1 ℝ W :=
  H1.ofWeak ℝ (hφ.continuous.memLp_of_hasCompactSupport hc)
    ((Elliptic.classicalGradient_smooth hφ).continuous.memLp_of_hasCompactSupport
      (Sobolev.classicalGradient_compact hc)) (Elliptic.classical_weak_gradient hφ)

theorem testH_ae {φ : X → W} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ⇑(testH hφ hc).value =ᵐ[volume] φ ∧
      ⇑(testH hφ hc).gradient =ᵐ[volume] classicalGradient φ :=
  H1.ofWeak_ae ℝ _ _ _

/-- Compactly supported smooth functions are dense in `H¹`. -/
theorem testH_dense (h : H1 ℝ W) : ∃ φ : ℕ → X → W, ∃ (hφ : ∀ n, ContDiff ℝ ∞ (φ n))
    (hc : ∀ n, HasCompactSupport (φ n)),
    Tendsto (fun n => testH (hφ n) (hc n)) atTop (𝓝 h) := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (H.dense (F := W) 1 ((graphEquiv W).symm h))
  choose φ hφ he using hv
  refine ⟨fun n => φ n, fun n => (φ n).smooth ⊤, hφ, ?_⟩
  have hl := ((graphEquiv W).continuous.tendsto _).comp ht
  rw [ContinuousLinearEquiv.apply_symm_apply] at hl
  refine hl.congr fun n => H1.ext (Lp.ext ?_)
  rw [Function.comp_apply, graphEquiv_value, ← he n]
  exact (H.read_schwartz (r := 1) (φ n) (zero 1)).trans (testH_ae _ _).1.symm

end Tests

section Divergence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The diagonal sum of a matrix of vectors. -/
def diagonalSum (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Form (Form V) →L[ℝ] V :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin 3 => V) i : Form V →L[ℝ] V).comp
    (PiLp.proj 2 (fun _ : Fin 3 => Form V) i)

omit [FiniteDimensional ℝ V] in
theorem diagonalSum_apply (D : Form (Form V)) : diagonalSum V D = ∑ i, D i i := by
  rw [diagonalSum, _root_.sum_apply]
  rfl

/-- The weak divergence `∑ᵢ ∂ᵢ Gᵢ` of a one-form of class `H¹`. -/
def divL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    H1 ℝ (Form V) →L[ℝ] L2Field V :=
  ((diagonalSum V).compLpL 2 volume).comp
    (Elliptic.nextDerivative (ContinuousLinearMap.id ℝ (L2Field (Form V))))

theorem divL_ae (G : H1 ℝ (Form V)) :
    ⇑(divL V G) =ᵐ[volume] fun x => ∑ i, G.gradient x i i := by
  filter_upwards [(diagonalSum V).coeFn_compLp G.gradient] with x hx
  exact hx.trans (diagonalSum_apply _)

theorem divL_test (G : H1 ℝ (Form V)) (φ : Test ⊤) :
    ∫ x, φ x • divL V G x = -∑ i, ∫ x, fderiv ℝ φ x (axis i) • G.value x i := by
  have hi (i : Fin 3) : HasWeakDeriv volume ⊤ [axis i] (fun x => G.value x i)
      (fun x => G.gradient x i i) :=
    (G.weak.2 i).postcomp (PiLp.proj 2 (fun _ : Fin 3 => V) i : Form V →L[ℝ] V)
  have he (i : Fin 3) : ∫ x, φ x • G.gradient x i i =
      -∫ x, fderiv ℝ φ x (axis i) • G.value x i := by
    have := (hi i).equation φ
    rw [List.length_singleton, pow_one, neg_one_smul] at this
    exact this
  rw [integral_congr_ae ((divL_ae G).mono fun x hx => by
    rw [hx, Finset.smul_sum]), integral_finsetSum _ fun i _ =>
      Sobolev.integrable_test_smul (hi i).target φ]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => he i

/-- Vanishing of the divergence is tested by compactly supported smooth functions. -/
theorem divL_eq_zero (G : H1 ℝ (Form V)) : divL V G = 0 ↔
    ∀ φ : Test ⊤, ∑ i, ∫ x, fderiv ℝ φ x (axis i) • G.value x i = 0 := by
  constructor
  · intro h φ
    have := divL_test G φ
    rw [h, integral_congr_ae ((Lp.coeFn_zero V 2 volume).mono fun x hx => by
      rw [hx, Pi.zero_apply, smul_zero]), integral_zero] at this
    exact neg_eq_zero.mp this.symm
  · intro h
    refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero V 2 volume).symm)
    have hz := (⊤ : Opens X).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (divL V G)).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
        fun φ h₁ h₂ h₃ => ?_
    · filter_upwards [hz] with x hx using hx (mem_univ x)
    · have := divL_test G ⟨φ, h₁, h₂, h₃⟩
      rw [h, neg_zero] at this
      exact this

end Divergence

end Curvature.Coulomb.Window
