import Curvature.Measure.Coarea.NullTransport.ChartMeasures
import Curvature.Measure.Coarea.SlabDivergence.Adjoint

/-!
# Ambient null divergence and adjoints

`sc:coarea:ambient-null-adjoint`. For an optical `u` the divergence of the
generator is `Div L = τ + L(log b)`. Integration by parts on `M[t₁,t₂]` for
`dV` and for `dt dμ` has cap terms with weights `1` and `n⁻¹`, which vanish
for test pairs supported in the open slab.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea

open Harmonic (X)

namespace NullSetting

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t u : M → ℝ} {J : Time.Domain} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := X) I g J t P j u)

/-- `τ + L(log b)`. -/
def expansion (p : M) : ℝ := h.tau p + mvfderiv I (fun q => Real.log (h.b q)) p (h.L p)

theorem divergence_eq (ho : h.Optical) :
    divergence h.metric.toSmoothMetric h.L = h.expansion := funext fun p => h.divergence_L ho p

/-- `Lf` for a complex function. -/
def along (f : M → ℂ) (p : M) : ℂ := mvfderiv I f p (h.L p)

variable {t₁ t₂ : J} {f w : M → ℂ}

/-- The slab `M[t₁,t₂]`. -/
def between (_h : NullSetting (V := X) I g J t P j u) (t₁ t₂ : J) : Set M :=
  t ⁻¹' Icc t₁.val t₂.val

/-- Test pairs whose support intersection in the slab is a compact subset of the open slab. -/
def interiorTests (_h : NullSetting (V := X) I g J t P j u) (t₁ t₂ : J) :
    Set ((M → ℂ) × (M → ℂ)) :=
  {q | IsC1Map I q.1 ∧ IsC1Map I q.2 ∧
    IsCompact (tsupport q.1 ∩ tsupport q.2 ∩ t ⁻¹' Icc t₁.val t₂.val) ∧
    tsupport q.1 ∩ tsupport q.2 ∩ t ⁻¹' Icc t₁.val t₂.val ⊆ t ⁻¹' Ioo t₁.val t₂.val}

omit [IsManifold I ∞ M] in
/-- The cap terms vanish for interior test pairs. -/
theorem cap_zero (hs : t₁.val < t₂.val) (hq : (f,w) ∈ h.interiorTests t₁ t₂)
    {r : J} (hr : r = t₁ ∨ r = t₂) (q : P r) :
    f (j r q) * w (j r q) = 0 := by
  by_contra hne
  have ht : t (j r q) = r.val := h.toTemporalSlab.level r q
  have hm : t (j r q) ∈ Icc t₁.val t₂.val := by
    rw [ht]
    rcases hr with rfl | rfl
    exacts [left_mem_Icc.mpr hs.le,right_mem_Icc.mpr hs.le]
  have h₁ : t (j r q) ∈ Ioo t₁.val t₂.val := hq.2.2.2
    ⟨⟨subset_tsupport f (left_ne_zero_of_mul hne),subset_tsupport w (right_ne_zero_of_mul hne)⟩,hm⟩
  rw [ht] at h₁
  rcases hr with rfl | rfl
  exacts [lt_irrefl _ h₁.1,lt_irrefl _ h₁.2]

theorem expansion_measurable [MeasurableSpace M] [BorelSpace M]
    (hatlas : HasChartExtensions I I (id : M → M)) (ho : h.Optical) : Measurable h.expansion := by
  rw [← h.divergence_eq ho]
  exact (continuous_divergence h.metric.toSmoothMetric hatlas h.smooth_L.c1).measurable

variable [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] (hatlas : HasChartExtensions I I (id : M → M))
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ X)
    (hs : t₁.val < t₂.val)

include hatlas hs in
/-- `sc:coarea:ambient-null-adjoint`(b), first formula. -/
theorem volume_adjoint (ho : h.Optical) (hf : IsC1Map I f) (hw : IsC1Map I w)
    (hK : IsCompact (tsupport f ∩ tsupport w ∩ h.between t₁ t₂)) :
    IntegrableOn (fun p => f p * h.along w p) (h.between t₁ t₂) (h.toTemporalSlab.dV a) ∧
    IntegrableOn (fun p => w p * (h.along f p + (h.expansion p : ℂ) * f p)) (h.between t₁ t₂)
      (h.toTemporalSlab.dV a) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val →
      Integrable (fun q => f (j r q) * w (j r q)) (h.toTemporalSlab.sliceVolume b r)) ∧
    ∫ p in h.between t₁ t₂, f p * h.along w p ∂h.toTemporalSlab.dV a =
      -(∫ p in h.between t₁ t₂, w p * (h.along f p + (h.expansion p : ℂ) * f p)
          ∂h.toTemporalSlab.dV a) +
      ((∫ q, f (j t₂ q) * w (j t₂ q) ∂h.toTemporalSlab.sliceVolume b t₂) -
        ∫ q, f (j t₁ q) * w (j t₁ q) ∂h.toTemporalSlab.sliceVolume b t₁) := by
  have H := h.toTemporalSlab.volume_parts hatlas hs a b h.smooth_L.c1 hf hw hK
  have he (r : J) : (fun q => f (j r q) * w (j r q) *
      ((lapse I g t (j r q) * mvfderiv I t (j r q) (h.L (j r q)) : ℝ) : ℂ)) =
      fun q => f (j r q) * w (j r q) := by
    funext q
    rw [h.L_time,show lapse I g t (j r q) * (h.n (j r q))⁻¹ = 1 from
      mul_inv_cancel₀ (h.n_pos _).ne',Complex.ofReal_one,mul_one]
  simp only [he] at H
  rw [h.divergence_eq ho] at H
  exact H

omit [MeasurableSpace E] [BorelSpace E] in
include hatlas hs in
/-- `sc:coarea:ambient-null-adjoint`(b), second formula. -/
theorem joint_adjoint (ho : h.Optical) (hf : IsC1Map I f) (hw : IsC1Map I w)
    (hK : IsCompact (tsupport f ∩ tsupport w ∩ h.between t₁ t₂)) :
    IntegrableOn (fun p => f p * h.along w p) (h.between t₁ t₂) (h.toTemporalSlab.joint b) ∧
    IntegrableOn (fun p => w p * (h.along f p + ((h.expansion p -
      mvfderiv I (fun q => Real.log (h.n q)) p (h.L p) : ℝ) : ℂ) * f p)) (h.between t₁ t₂)
      (h.toTemporalSlab.joint b) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val → Integrable (fun q => f (j r q) * w (j r q) *
      (((h.n (j r q))⁻¹ : ℝ) : ℂ)) (h.toTemporalSlab.sliceVolume b r)) ∧
    ∫ p in h.between t₁ t₂, f p * h.along w p ∂h.toTemporalSlab.joint b =
      -(∫ p in h.between t₁ t₂, w p * (h.along f p + ((h.expansion p -
          mvfderiv I (fun q => Real.log (h.n q)) p (h.L p) : ℝ) : ℂ) * f p)
            ∂h.toTemporalSlab.joint b) +
      ((∫ q, f (j t₂ q) * w (j t₂ q) * (((h.n (j t₂ q))⁻¹ : ℝ) : ℂ)
          ∂h.toTemporalSlab.sliceVolume b t₂) -
        ∫ q, f (j t₁ q) * w (j t₁ q) * (((h.n (j t₁ q))⁻¹ : ℝ) : ℂ)
          ∂h.toTemporalSlab.sliceVolume b t₁) := by
  have H := h.toTemporalSlab.joint_parts hatlas hs b h.smooth_L.c1 hf hw h.smooth_n.map hK
  simp only [h.L_time] at H
  rw [h.divergence_eq ho] at H
  exact H

include hatlas hs in
/-- `L^*_{dV} = -L - τ - L(log b)`. -/
theorem volume_formal (ho : h.Optical) :
    HasComplexAdjoint I ((h.toTemporalSlab.dV a).restrict (h.between t₁ t₂)) h.L h.expansion
      (h.interiorTests t₁ t₂) := by
  refine ⟨h.smooth_L.c1,h.expansion_measurable hatlas ho,fun f w hq => ?_⟩
  obtain ⟨h₁,h₂,-,h₃⟩ := h.volume_adjoint hatlas a (EuclideanSpace.basisFun (Fin 3) ℝ) hs ho
    hq.1 hq.2.1 hq.2.2.1
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  simp only [h.cap_zero hs hq (.inl rfl),h.cap_zero hs hq (.inr rfl),integral_zero,sub_zero,
    add_zero]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
include hatlas hs in
/-- `L^*_{dt dμ} = -L - τ - L(log b) + L(log n)`. -/
theorem joint_formal (ho : h.Optical) :
    HasComplexAdjoint I ((h.toTemporalSlab.joint b).restrict (h.between t₁ t₂)) h.L
      (fun p => h.expansion p - mvfderiv I (fun q => Real.log (h.n q)) p (h.L p))
      (h.interiorTests t₁ t₂) := by
  have hl : IsC1Map I fun q => Real.log (h.n q) := h.smooth_n.map.log fun p => (h.n_pos p).ne'
  refine ⟨h.smooth_L.c1,(h.expansion_measurable hatlas ho).sub
    (hl.continuous_along h.smooth_L.c1).measurable,fun f w hq => ?_⟩
  obtain ⟨h₁,h₂,-,h₃⟩ := h.joint_adjoint hatlas b hs ho hq.1 hq.2.1 hq.2.2.1
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  simp only [h.cap_zero hs hq (.inl rfl),h.cap_zero hs hq (.inr rfl),zero_mul,integral_zero,
    sub_zero,add_zero]
  rfl

end NullSetting

end Curvature.Coarea
