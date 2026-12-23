import Curvature.Aggregation.OrientedGram.WindowDivergence

/-!
# The flux formula on a temporal slab

Item (1) of Remark `st:a17-oriented-gram:background` for a complexified section `J = V + iW` that is
C¹ on the closed window `t₁ ≤ t ≤ t₂` of a temporal slab and vanishes there off a compact set. The
divergence is absolutely integrable for the physical volume, the densities `n dt(J)` are absolutely
integrable on every slice, and the integral of the divergence is the difference of the two cap
integrals. An empty cap contributes zero. The real case is
`Curvature.Coarea.TemporalSlab.slab_divergence`.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Coarea
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The flux density `n dt(J) = n (dt(V) + i dt(W))` of `J = V + iW` through the slices. -/
def clockPart (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (V W : ∀ p : M, TangentSpace I p) (p : M) : ℂ :=
  (lapse I g t p : ℂ) * complexPart (mvfderiv I t p (V p)) (mvfderiv I t p (W p))

variable {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := X) I g J t P j) [IsManifold I ∞ M]
    [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] (hatlas : HasChartExtensions I I (id : M → M))
    {t₁ t₂ : J} (hs : t₁.val < t₂.val) {V W V' W' : ∀ p : M, TangentSpace I p}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The flux density is complex linear in the section. -/
theorem clockPart_linear (c : ℂ) (p : M) :
    clockPart I g t (fun q => c.re • V q + (-c.im) • W q + V' q)
        (fun q => c.re • W q + c.im • V q + W' q) p =
      c * clockPart I g t V W p + clockPart I g t V' W' p := by
  simp only [clockPart,map_add,map_smul,smul_eq_mul,complexPart]
  apply Complex.ext <;> (simp; ring)

section Pointwise

variable {p : M} (hp : p ∈ t ⁻¹' Icc t₁.val t₂.val)
include h hatlas hs hp

/-- The product rule for real sections and scalars that are C¹ near `p` on the closed window. -/
theorem window_product_real {f : M → ℝ} (hV : LocalField I (t ⁻¹' Icc t₁.val t₂.val) V p)
    (hf : LocalScalar I (t ⁻¹' Icc t₁.val t₂.val) f p) :
    divergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) (fun q => f q • V q) p =
      f p * divergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V p +
        derivativeOn I (t ⁻¹' Icc t₁.val t₂.val) f V p := by
  obtain ⟨C,-⟩ := h.slab_manifold hatlas hs
  exact divergenceOn_smul C h.metric ⟨p,hp⟩ hV hf

/-- `Div (fJ) = f Div J + df(J)` for a complex scalar and a complexified section, both C¹ near `p`
on the closed window. -/
theorem window_product {f : M → ℂ} (hV : LocalField I (t ⁻¹' Icc t₁.val t₂.val) V p)
    (hW : LocalField I (t ⁻¹' Icc t₁.val t₂.val) W p)
    (hr : LocalScalar I (t ⁻¹' Icc t₁.val t₂.val) (fun q => (f q).re) p)
    (hi : LocalScalar I (t ⁻¹' Icc t₁.val t₂.val) (fun q => (f q).im) p) :
    complexDivergenceOn I g (t ⁻¹' Icc t₁.val t₂.val)
        (fun q => (f q).re • V q + (-(f q).im) • W q)
        (fun q => (f q).re • W q + (f q).im • V q) p =
      f p * complexDivergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V W p +
        complexDerivativeOn I (t ⁻¹' Icc t₁.val t₂.val) f V W p := by
  obtain ⟨C,-⟩ := h.slab_manifold hatlas hs
  exact complexDivergenceOn_smul C h.metric ⟨p,hp⟩ hV hW hr hi

/-- The divergence of complexified sections on the window is complex linear. -/
theorem window_linear (hV : LocalField I (t ⁻¹' Icc t₁.val t₂.val) V p)
    (hW : LocalField I (t ⁻¹' Icc t₁.val t₂.val) W p)
    (hV' : LocalField I (t ⁻¹' Icc t₁.val t₂.val) V' p)
    (hW' : LocalField I (t ⁻¹' Icc t₁.val t₂.val) W' p) (c : ℂ) :
    complexDivergenceOn I g (t ⁻¹' Icc t₁.val t₂.val)
        (fun q => c.re • V q + (-c.im) • W q + V' q)
        (fun q => c.re • W q + c.im • V q + W' q) p =
      c * complexDivergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V W p +
        complexDivergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V' W' p := by
  obtain ⟨C,-⟩ := h.slab_manifold hatlas hs
  exact complexDivergenceOn_linear C h.metric ⟨p,hp⟩ hV hW hV' hW' c

/-- For sections of class C¹ on the whole slab the derivatives within the window are those of the
slab, so the divergence is the trace of the Levi-Civita derivative. -/
theorem window_field (hV : IsC1Field I V) (hW : IsC1Field I W) :
    complexDivergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V W p =
      Optical.HessianProjection.complexDivergence h.metric.toSmoothMetric V W p := by
  obtain ⟨C,-⟩ := h.slab_manifold hatlas hs
  exact congrArg₂ complexPart (C.divergenceOn_field h.metric hatlas hV ⟨p,hp⟩)
    (C.divergenceOn_field h.metric hatlas hW ⟨p,hp⟩)

end Pointwise

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ X)

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E] in
/-- Integrals over an empty cap are zero. -/
theorem empty_cap (r : J) [IsEmpty (P r)] (F : P r → ℂ) : ∫ q, F q ∂h.sliceVolume b r = 0 := by
  rw [h.sliceVolume_empty,integral_zero_measure]

include hatlas hs in
/-- The flux formula `∫ Div J dμ₄ = [∫ n dt(J) dμ_t]` between the times `t₁ < t₂`, for a
complexified section `J = V + iW` of class C¹ over the closed window that vanishes there off a
compact set. All integrals converge absolutely. -/
theorem window_flux {L : Set M} (hL : IsCompact L)
    (hV : IsC1FieldOn I (t ⁻¹' Icc t₁.val t₂.val) V)
    (hW : IsC1FieldOn I (t ⁻¹' Icc t₁.val t₂.val) W)
    (h₀ : ∀ p ∈ t ⁻¹' Icc t₁.val t₂.val, p ∉ L → V p = 0 ∧ W p = 0) :
    IntegrableOn (complexDivergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V W)
      (t ⁻¹' Icc t₁.val t₂.val) (h.dV a) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val →
      Integrable (fun q => clockPart I g t V W (j r q)) (h.sliceVolume b r)) ∧
    ∫ p in t ⁻¹' Icc t₁.val t₂.val,
        complexDivergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V W p ∂h.dV a =
      (∫ q, clockPart I g t V W (j t₂ q) ∂h.sliceVolume b t₂) -
        ∫ q, clockPart I g t V W (j t₁ q) ∂h.sliceVolume b t₁ :=
  h.slab_divergence_complex hatlas hs a b hL hV hW h₀

end Curvature.Aggregation.OrientedGram
