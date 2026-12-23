import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# The disintegration of the slab and of the leaves over the levels of a phase

Lemmas `st:strichartz-energy-bridge:hessian-fixed-time` and
`st:strichartz-energy-bridge:hessian-L4`, the geometric part. At a fixed angle the measure
`d𝓜 = n dt dμ_t` is the integral over the levels of
the face measures `n dt dA` with density `b`, and the leaf volume is the integral of the section
areas with the same density. A square bound on every level therefore bounds the integral of any
Borel function of the level.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology
noncomputable section

universe w

namespace Curvature.Strichartz

open Angular (Sphere)
open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4

/-- A change of the sign of the level does not change the integral over the levels. -/
theorem lintegral_sign {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) (f : ℝ → ℝ≥0∞) :
    ∫⁻ v, f (-σ * v) = ∫⁻ v, f v := by
  rcases hσ with h | h
  · simp only [h,neg_neg,one_mul]
  · simp only [h,neg_one_mul]
    exact lintegral_neg_eq_self f

/-- The integral of a square times a function of the level, for a measure which disintegrates over
the levels with a bounded density. -/
theorem level_bound {M : Type*} [MeasurableSpace M] {μ : Measure M} {m : ℝ → Measure M}
    {b u : M → ℝ} (hd : ∀ f : M → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂μ = ∫⁻ v, ∫⁻ p, f p * ENNReal.ofReal (b p) ∂m v)
    (hl : ∀ v, ∀ᵐ p ∂m v, u p = v) {B : ℝ≥0∞} (hb : ∀ p, ENNReal.ofReal (b p) ≤ B)
    (hu : Measurable u) {ρ : M → ℝ≥0∞} (hρ : Measurable ρ) {G : ℝ≥0∞}
    (hG : ∀ v, ∫⁻ p, ρ p^2 ∂m v ≤ G) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ p, ρ p^2 * ψ (u p) ∂μ ≤ B * G * ∫⁻ v, ψ v := by
  refine (hd (fun p => ρ p^2 * ψ (u p)) ((hρ.pow_const 2).mul (hψ.comp hu))).trans_le ?_
  rw [← lintegral_const_mul _ hψ]
  refine lintegral_mono fun v => ?_
  calc ∫⁻ p, ρ p^2 * ψ (u p) * ENNReal.ofReal (b p) ∂m v
      ≤ ∫⁻ p, ψ v * B * ρ p^2 ∂m v := lintegral_mono_ae ((hl v).mono fun p hp => by
        rw [hp]
        exact (mul_le_mul_right (hb p) _).trans_eq (by ring))
    _ = ψ v * B * ∫⁻ p, ρ p^2 ∂m v := lintegral_const_mul _ (hρ.pow_const 2)
    _ ≤ ψ v * B * G := mul_le_mul_right (hG v) _
    _ = B * G * ψ v := by ring

namespace Phase

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)
    {τ : ℝ} {u : M × Sphere → ℝ} (U : Phase A₄ g t τ u)

attribute [local instance] Atoms.FramedSlab.countable

/-- The spacetime measure is the integral of the face measures with density `b`. -/
theorem space_coarea (θ : Sphere) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂h.slab.spaceVolume =
      ∫⁻ v, ∫⁻ p, f p * ENNReal.ofReal (U.b p θ) ∂U.faceMeasure h θ v := by
  let S := U.slab h θ
  have h₁ := S.null.volume_disintegration (EuclideanSpace.basisFun (Fin 4) ℝ)
  have hb : Measurable fun p => f p * ENNReal.ofReal (S.null.b p) :=
    hf.mul h₁.measurable.ennreal_ofReal
  refine (h₁.disintegrate f hf).trans ((lintegral_sign U.sign _).symm.trans
    (lintegral_congr fun v => ?_))
  refine (lintegral_map hb measurable_subtype_coe).symm.trans ?_
  exact lintegral_congr fun p => by rw [S.null_b]; rfl

/-- The volume of a leaf is the integral of the section areas with density `b`. -/
theorem slice_coarea (θ : Sphere) (s : J) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂h.slab.slab.slice (EuclideanSpace.basisFun (Fin 3) ℝ) s.val =
      ∫⁻ v, ∫⁻ p, f p * ENNReal.ofReal (U.b p θ) ∂U.sectionArea h θ s v := by
  let S := U.slab h θ
  refine (S.null.slice_decomposition (EuclideanSpace.basisFun (Fin 3) ℝ) hf s.val).trans
    ((lintegral_sign U.sign _).symm.trans (lintegral_congr fun v => ?_))
  exact lintegral_congr fun p => by rw [S.null_b]; rfl

/-- The section areas are carried by the levels of the phase. -/
theorem section_level (θ : Sphere) (s : J) (v : ℝ) :
    ∀ᵐ p ∂U.sectionArea h θ s v, u (p,θ) = v := by
  let S := U.slab h θ
  letI := (S.null.embedded s (-τ * v)).charted
  have hm : MeasurableSet {p | u (p,θ) = v} :=
    (isClosed_eq (Coarea.scalar_contMDiff S.smooth_u).continuous continuous_const).measurableSet
  change ∀ᵐ p ∂S.null.sectionMeasure s (-τ * v), u (p,θ) = v
  rw [S.null.sectionMeasure_eq s (-τ * v),
    ae_map_iff (S.null.section_smooth s _).continuous.measurable.aemeasurable hm]
  exact Eventually.of_forall fun x => (S.level v).ge
    (show Coarea.oriented τ (fun q => u (q,θ)) x.val.val = -τ * v from x.property.2)

variable {Cb : ℝ≥0} (hb : ∀ p θ, U.b p θ ≤ Cb)
include hb

/-- The bound over the slab by the supremum of the face integrals. -/
theorem face_levels (θ : Sphere) {ρ : M → ℝ≥0∞} (hρ : Measurable ρ) {G : ℝ≥0∞}
    (hG : ∀ v, ∫⁻ p, ρ p^2 ∂U.faceMeasure h θ v ≤ G) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ p, ρ p^2 * ψ (u (p,θ)) ∂h.slab.spaceVolume ≤ Cb * G * ∫⁻ v, ψ v :=
  level_bound (b := fun p => U.b p θ) (fun _ hf => U.space_coarea h θ hf)
    (fun v => (U.slab h θ).face_level v)
    (fun p => (ENNReal.ofReal_le_ofReal (hb p θ)).trans_eq (ENNReal.ofReal_coe_nnreal))
    (Coarea.scalar_contMDiff (U.slab h θ).smooth_u).continuous.measurable hρ hG hψ

/-- The bound over a leaf by the supremum of the section integrals. -/
theorem section_levels (θ : Sphere) (s : J) {ρ : M → ℝ≥0∞} (hρ : Measurable ρ) {G : ℝ≥0∞}
    (hG : ∀ v, ∫⁻ p, ρ p^2 ∂U.sectionArea h θ s v ≤ G) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ p, ρ p^2 * ψ (u (p,θ)) ∂h.slab.slab.slice (EuclideanSpace.basisFun (Fin 3) ℝ) s.val ≤
      Cb * G * ∫⁻ v, ψ v :=
  level_bound (b := fun p => U.b p θ) (fun _ hf => U.slice_coarea h θ s hf)
    (U.section_level h θ s)
    (fun p => (ENNReal.ofReal_le_ofReal (hb p θ)).trans_eq (ENNReal.ofReal_coe_nnreal))
    (Coarea.scalar_contMDiff (U.slab h θ).smooth_u).continuous.measurable hρ hG hψ

end Phase
end Curvature.Strichartz
