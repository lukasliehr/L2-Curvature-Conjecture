import Curvature.AngularCutoff.Norms
import Curvature.Measure.ChartDensity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section integrals and their background facts

Remarks `st:x3-116:bg-integration`, `st:fd116-3:background` and
`st:a19-angular-heat:background`. The product integral facts need only
s-finite measures, separately for each order of integration. The planar
formula is the chart density of the induced metric for a chart onto the
whole plane, also after pushing the area measure into the ambient manifold.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.AngularCutoff.Sections

section Products
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- The s-finite measures are the countable sums of finite ones and include
the σ-finite measures. -/
theorem s_finite (μ : Measure X) :
    (SFinite μ ↔ ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧ μ = Measure.sum m) ∧
    (SigmaFinite μ → SFinite μ) :=
  ⟨⟨fun h => h.1, fun h => ⟨h⟩⟩, fun _ => inferInstance⟩

/-- Tonelli's theorem in both orders. -/
theorem tonelli {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    (SFinite ν → ∫⁻ z, f z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
    (SFinite μ → SFinite ν → ∫⁻ z, f z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν) :=
  ⟨fun _ => lintegral_prod f hf, fun _ _ => lintegral_prod_symm f hf⟩

/-- The section integrals of a jointly measurable function are measurable. -/
theorem measurable {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (SFinite ν → Measurable fun x => ∫⁻ y, f (x, y) ∂ν) ∧
    (SFinite μ → Measurable fun y => ∫⁻ x, f (x, y) ∂μ) :=
  ⟨fun _ => hf.lintegral_prod_right', fun _ => hf.lintegral_prod_left'⟩

/-- Bounds, restriction, constants and rectangles for extended integrals. -/
theorem elementary (μ : Measure X) (ν : Measure Y) :
    (∀ f g : X → ℝ≥0∞, (∀ x, f x ≤ g x) → ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ) ∧
    (∀ (f : X → ℝ≥0∞) (A B : Set X), A ⊆ B → ∫⁻ x in A, f x ∂μ ≤ ∫⁻ x in B, f x ∂μ) ∧
    (∀ c : ℝ≥0∞, ∫⁻ _, c ∂μ = c * μ univ) ∧
    (SigmaFinite ν → ∀ (A : Set X) (B : Set Y), μ.prod ν (A ×ˢ B) = μ A * ν B) :=
  ⟨fun _ _ h => lintegral_mono h, fun _ _ _ h => lintegral_mono_set h, lintegral_const,
    fun _ => Measure.prod_prod⟩

/-- Fatou's inequality for measurable and for a.e. measurable functions. -/
theorem fatou (μ : Measure X) (g : ℕ → X → ℝ≥0∞)
    (hg : (∀ n, Measurable (g n)) ∨ ∀ n, AEMeasurable (g n) μ) :
    ∫⁻ x, liminf (fun n => g n x) atTop ∂μ ≤ liminf (fun n => ∫⁻ x, g n x ∂μ) atTop :=
  lintegral_liminf_le' (hg.elim (fun h n => (h n).aemeasurable) id)

end Products

section Borel
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Continuous maps of Borel spaces are measurable, and Borel maps into a
Euclidean space are a.e. strongly measurable for every measure. -/
theorem borel_maps :
    (∀ f : X → Y, Continuous f → Measurable f) ∧
    ∀ (n : ℕ) (f : X → EuclideanSpace ℝ (Fin n)) (μ : Measure X), Measurable f →
      AEStronglyMeasurable f μ :=
  ⟨fun _ h => h.measurable, fun _ _ _ h => h.aestronglyMeasurable⟩

/-- The product σ-algebra of two second-countable Borel spaces is Borel. This
includes intervals, Euclidean spaces, open subsets of them and the sphere. -/
theorem product_borel [SecondCountableTopology X] [SecondCountableTopology Y] :
    BorelSpace (X × Y) ∧ SecondCountableTopology (X × Y) := ⟨inferInstance, inferInstance⟩

/-- Products of an interval, two Euclidean spaces and an open part of a sphere chart. -/
theorem interval_product (I : Set ℝ) (m n : ℕ) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    BorelSpace (I × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × U) := inferInstance

end Borel

/-- The Cauchy--Schwarz inequality for finite real arrays. -/
theorem cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, b i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s a b

/-- Powers with a nonnegative exponent are continuous and monotone on `[0,∞)`. -/
theorem powers {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun x : ℝ≥0 => x ^ r) ∧ ContinuousOn (fun x : ℝ => x ^ r) (Ici 0) ∧
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → x ^ r ≤ y ^ r :=
  ⟨continuousOn_univ.mp (NNReal.continuousOn_rpow_const (.inr hr)),
    (Real.continuous_rpow_const hr).continuousOn, fun _ _ hx h => Real.rpow_le_rpow hx h hr⟩

/-- The substitution rule for an injective map with derivative within a Borel set. -/
theorem substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {S : Set E} (hS : MeasurableSet S) {F : E → E} (hi : InjOn F S)
    {A : E → E →L[ℝ] E} (hA : ∀ x ∈ S, HasFDerivWithinAt F (A x) S x) (g : E → ℝ≥0∞) :
    ∫⁻ y in F '' S, g y ∂μ = ∫⁻ x in S, ENNReal.ofReal |(A x).det| * g (F x) ∂μ :=
  lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS hA hi g

/-- The increment of a map with interval integrable derivative, for either orientation. -/
theorem increment {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {a b : ℝ} {H : ℝ → B} (hd : ∀ r ∈ uIcc a b, DifferentiableAt ℝ H r)
    (hi : IntervalIntegrable (deriv H) volume a b) : ∫ r in a..b, deriv H r = H b - H a :=
  intervalIntegral.integral_deriv_eq_sub hd hi

section Planar
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [MeasurableSpace N]
    [BorelSpace N] [SecondCountableTopology N] {g : BilinearField 𝓘(ℝ, F) N}

/-- The induced metric matrix of a parametrized surface. -/
def gram (g : BilinearField 𝓘(ℝ, F) N) (Y : Plane → N) (y : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k => g (Y y) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, F) Y y (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, F) Y y (EuclideanSpace.single k 1))

/-- Integration over a section `S` with one chart onto the whole plane. The
area measure of the induced positive metric has the density `√det γ`, on the
section itself and after pushing it forward to the ambient manifold. -/
theorem planar (hg : SmoothMetric 𝓘(ℝ, F) g) (S : Set N) [ChartedSpace Plane S]
    [IsManifold 𝓘(ℝ, Plane) ∞ S]
    (hj : IsSmoothEmbedding 𝓘(ℝ, Plane) 𝓘(ℝ, F) ∞ (Subtype.val : S → N))
    (hpos : ∀ p u, u ≠ 0 → 0 < inducedField 𝓘(ℝ, Plane) 𝓘(ℝ, F) (Subtype.val : S → N) g p u u)
    (X : MetricCoordinates 𝓘(ℝ, Plane) S) (hs : X.source = univ) (ht : X.target = univ) :
    ∃ hh : SmoothMetric 𝓘(ℝ, Plane)
        (inducedField 𝓘(ℝ, Plane) 𝓘(ℝ, F) (Subtype.val : S → N) g),
      let μ := hh.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ)
      let γ := gram g fun y => (X.toFun y : N)
      (∀ f : S → ℝ≥0∞, Measurable f →
        ∫⁻ p, f p ∂μ = ∫⁻ y, f (X.toFun y) * ENNReal.ofReal √(γ y).det) ∧
      ∀ f : N → ℝ≥0∞, Measurable f →
        ∫⁻ p, f p ∂μ.map Subtype.val =
          ∫⁻ y, f (X.toFun y) * ENNReal.ofReal √(γ y).det := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hh : SmoothMetric 𝓘(ℝ, Plane)
      (inducedField 𝓘(ℝ, Plane) 𝓘(ℝ, F) (Subtype.val : S → N) g) := by
    refine smooth_embedded_metric hg hj fun p => ?_
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    by_contra hne
    exact (hpos p u hne).ne' (by rw [hu]; rfl)
  have hd (y : Plane) : X.density b (inducedField 𝓘(ℝ, Plane) 𝓘(ℝ, F) (Subtype.val : S → N) g) y =
      √(gram g (fun y => (X.toFun y : N)) y).det := by
    have hy : y ∈ X.source := hs ▸ mem_univ y
    rw [induced_density X b hh hpos hy]
    have hX : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) X.toFun y :=
      ((X.parametrization y hy).contMDiffAt (by rw [hs]; exact univ_mem)).mdifferentiableAt
        one_ne_zero
    have hc := mfderiv_comp y (hj.contMDiff.mdifferentiable (by simp) (X.toFun y)) hX
    have he : X.paramD y = mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) X.toFun y := by
      rw [MetricCoordinates.paramD, hs, mfderivWithin_univ]
    congr 2
    ext i k
    simp only [gram, Matrix.of_apply, he, b, EuclideanSpace.basisFun_apply]
    change _ = g _ (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, F) (Subtype.val ∘ X.toFun) y _)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, F) (Subtype.val ∘ X.toFun) y _)
    rw [hc]
    rfl
  have h (f : S → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ p, f p ∂hh.volumeMeasure b =
        ∫⁻ y, f (X.toFun y) * ENNReal.ofReal √(gram g (fun y => (X.toFun y : N)) y).det := by
    rw [hh.lintegral_volumeMeasure b X hf (ht ▸ subset_univ _), hs, Measure.restrict_univ]
    exact lintegral_congr fun y => by rw [hd]
  exact ⟨hh, h, fun f hf => (lintegral_map hf measurable_subtype_coe).trans
    (h _ (hf.comp measurable_subtype_coe))⟩

end Planar
end Curvature.AngularCutoff.Sections
