import Curvature.ProductSlab.Completed.Chart
import Curvature.Strichartz.FixedFace.Lengths
import Curvature.Strichartz.FixedFace.Tensors
import Curvature.Strichartz.Parametrix.Phase

/-!
# Fixed-face data for the exact wave estimates

Definition `st:fm149-1:wave-data`. The data consist of the normal product on `[0,S]` with its
signed phases, which are jointly smooth in the point and the direction, the comparison and lapse
bounds, the flux identity on the sublevel domains of all labels, the Sobolev bound for all slice
tensors and the section bound at K, the coefficient bound for the full lowered arrays at
`b = KMε`, the scalar multiplier bound at `β = M²ε` and the positive weight. The statements of the
text on the differentials, the faces, the gradient and the generator are proved below.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms (Test)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open ProductSlab (Data Face Framed Window valueSize gradientSize testElement)
open Restart.Completed (length metricSlope)
open _root_.Curvature.Sobolev.Homogeneous (DotH1)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

variable {S : ℝ}

/-- The phase `u_σ` as a function of the point of `[0,S] × ℝ³` and the direction. -/
def jointPhase (D : Data S) (σ : Sign) (z : (D.full.J × Space) × Sphere) : ℝ :=
  D.phi D.full σ z.2 z.1

/-- Definition `st:fm149-1:wave-data` for the normal product and the phases of D, with the
constants `Λ, K, ε, M` and the weight `η`. Here `m = Mε`, `b = Km` and `β = M²ε`. -/
structure WaveData (D : Data S) (Λ K ε M η : ℝ) : Prop where
  /-- The constants satisfy `Λ, K ≥ 1`, and `1/2 ≤ n ≤ 1` and `Λ⁻¹I ≤ g(t) ≤ ΛI`. -/
  cut : D.Cut D.full Λ K
  /-- The norm of `D_x g` in `L^∞_t L³(dx)` is finite. -/
  slope : metricSlope D.leaf 0 S < ⊤
  /-- The two phases are smooth in the point and the direction. -/
  joint : ∀ σ, SmoothScalar (ModelWithCorners.prod A (𝓡 2)) (jointPhase D σ)
  /-- Item 1, the flux identity on `{-σu_σ ≤ c, r ≤ t ≤ r'}` for all tests on the strip. -/
  balance : D.StripBalance D.full
  /-- Item 2 for compactly supported smooth slice tensors. -/
  tensors : TensorSobolev D.toFramed D.full K
  /-- Item 2 for the sections. -/
  sections : D.Sections D.full K
  eps_nonneg : 0 ≤ ε
  one_le_M : 1 ≤ M
  weight_pos : 0 < η
  weight_le : η ≤ (40 * K * (10 ^ 4 * K ^ 2))⁻¹
  threshold : max (M ^ 2 * ε) (K * (M * ε)) ≤ η
  /-- Item 3, with square sums over all lowered matrix entries. -/
  coefficients : fullCoefficientSize D.toFramed D.full ≤ ENNReal.ofReal (K * (M * ε))
  /-- Item 4. -/
  multiplier : ∀ (α γ : Fin 4) (f : D.full.J × Space → ℝ), Test A f →
    D.total D.full 2 (D.contraction D.full α γ f) ≤
      ENNReal.ofReal (M ^ 2 * ε) * D.multiplierNorm D.full f

section Phases

variable (D : Data S) (σ : Sign) (θ : Sphere)

/-- The differentials of `t` and `-σu_σ` are independent at every point. -/
theorem differentials_independent (q : D.full.J × Space) : LinearIndependent ℝ
    ![mvfderiv A (cutClock D.full.J) q,mvfderiv A (D.w D.full σ θ) q] :=
  (D.null D.full σ θ).independent q

/-- The spacetime gradient `𝐃u_σ = σ|du_σ|(T + σ∇u_σ/|du_σ|)`. -/
theorem phase_gradient (q : D.full.J × Space) :
    gradient A (D.metric D.full) (D.phi D.full σ θ) q =
      (σ.val * Coarea.slope A (D.metric D.full) (cutClock D.full.J) (D.phi D.full σ θ) q) •
        (normal A (D.metric D.full) (cutClock D.full.J) q +
          (σ.val / Coarea.slope A (D.metric D.full) (cutClock D.full.J) (D.phi D.full σ θ) q) •
            Coarea.sliceGradient A (D.metric D.full) (cutClock D.full.J)
              (D.phi D.full σ θ) q) := by
  have h := D.phase D.full σ θ
  have hp := (h.slope_pos q).ne'
  have hs : σ.val * σ.val = 1 := by
    rcases σ.property with hσ | hσ <;> rw [hσ] <;> norm_num
  have hg : Coarea.sliceGradient A (D.metric D.full) (cutClock D.full.J) (D.phi D.full σ θ) q =
      gradient A (D.metric D.full) (D.phi D.full σ θ) q +
        (-σ.val * Coarea.slope A (D.metric D.full) (cutClock D.full.J) (D.phi D.full σ θ) q) •
          normal A (D.metric D.full) (cutClock D.full.J) q := by
    rw [← h.signed q]
    rfl
  rw [smul_add,smul_smul,hg,smul_add,smul_smul]
  have h₁ : σ.val * Coarea.slope A (D.metric D.full) (cutClock D.full.J) (D.phi D.full σ θ) q *
      (σ.val / Coarea.slope A (D.metric D.full) (cutClock D.full.J) (D.phi D.full σ θ) q) = 1 := by
    field_simp
    linarith
  rw [h₁,one_smul,one_mul,neg_mul,neg_smul]
  abel

/-- The label `(σ,θ,c,[r,r'])` of a nonempty set `{-σu_σ = c, r ≤ t ≤ r'}`. -/
theorem face_carrier (H : Face D D.full) :
    H.carrier = {q | -H.σ.val * D.u H.σ H.θ q = H.c ∧ q.1.val ∈ Icc H.r H.r'} := by
  rfl

/-- Each face is a smoothly embedded null hypersurface of its strip, with boundary only in the two
caps. Its image in the product is the set of the label, and its future null generator normalized
by `𝐠(ℓ,T) = -1` is `ℓ = T + σ∇u_σ/|du_σ|`. -/
theorem face_embedded (H : Face D D.full) :
    letI := (H.strip.faceAtlas H.c).charted
    ∃ h : Atoms.NullFace A (D.metric H.window) (cutClock H.window.J) H.r H.r'
        (Subtype.val : Coarea.Sheet (D.w H.window H.σ H.θ) H.c → H.window.J × Space),
      range H.embed = H.carrier ∧
      ∀ p, mfderiv A A (Optical.ReferenceCut.cut H.le) p.val (h.L p) =
        normal A (D.metric D.full) (cutClock D.full.J) (H.embed p) +
          (H.σ.val / Coarea.slope A (D.metric D.full) (cutClock D.full.J)
            (D.phi D.full H.σ H.θ) (H.embed p)) •
              Coarea.sliceGradient A (D.metric D.full) (cutClock D.full.J)
                (D.phi D.full H.σ H.θ) (H.embed p) := by
  letI := (H.strip.faceAtlas H.c).charted
  refine ⟨H.nullFace,H.range_embed,fun p => (H.generator_face p).trans ?_⟩
  rw [← H.N_eq]
  exact (H.generator (H.embed p)).1

/-- Restrictions of a face to an empty or singleton set of times have zero integrals. -/
theorem face_degenerate (H : Face D D.full) {I : Set ℝ} (hI : I.Subsingleton)
    (F : D.full.J × Space → ℝ≥0∞) : ∫⁻ q in {q | q.1.val ∈ I}, F q ∂H.measure = 0 := by
  refine setLIntegral_measure_zero _ _ ?_
  rcases hI.eq_empty_or_singleton with h | ⟨s,h⟩
  · simp [h]
  · simpa only [h,mem_singleton_iff] using H.measure_time s

/-- The supremum of nonnegative face norms over an empty family is zero. -/
theorem face_supremum_empty [IsEmpty (Face D D.full)] (F : Face D D.full → ℝ≥0∞) :
    ⨆ H, F H = 0 := ProductSlab.CommonChart.empty_faces F

/-- An empty section `{-σu_σ = c} ∩ Σ_t` has zero area. -/
theorem area_empty {c : ℝ} {t : D.full.J} (h : ∀ x, D.w D.full σ θ (t,x) ≠ c) :
    D.area D.full σ θ c t = 0 := by
  haveI : IsEmpty ((D.null D.full σ θ).sectionDomain t c) := ⟨fun x => h x.val x.property.2⟩
  rw [Data.area,(D.null D.full σ θ).area_empty,Measure.map_zero]

end Phases

namespace WaveData

variable {D : Data S} {Λ K ε M η : ℝ} (h : WaveData D Λ K ε M η)
include h

theorem one_le_K : 1 ≤ K := h.cut.one_le

/-- The Sobolev bounds for real scalars and covectors with the same constant. -/
theorem sobolev : D.Sobolev D.full K := h.tensors.sobolev

/-- Item 2 on the scalar completion in the gradient norm, with the representative in `L⁶`. -/
theorem completion (r : D.full.J) (u : DotH1 ℝ ℝ) : valueSize (D.form D.full r) u ≤
    ENNReal.ofReal K * gradientSize (D.form D.full r) u :=
  ProductSlab.Framed.Sobolev.completion D.toFramed D.full h.cut h.sobolev r u

/-- Item 2 for the section `{-σu_σ = c} ∩ Σ_t` of any slice, including the two caps and empty
sections. -/
theorem section_four (σ : Sign) (θ : Sphere) (c : ℝ) (t : D.full.J) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (h₆ : eLpNorm f 6 (D.μ (D.time D.full t)) < ⊤)
    (h₂ : eLpNorm (fun x => length (D.form D.full t x) (fderiv ℝ f x)) 2
      (D.μ (D.time D.full t)) < ⊤) :
    eLpNorm f 4 (D.area D.full σ θ c t) ^ 4 ≤ ENNReal.ofReal K *
      eLpNorm f 6 (D.μ (D.time D.full t)) ^ 3 *
        eLpNorm (fun x => length (D.form D.full t x) (fderiv ℝ f x)) 2
          (D.μ (D.time D.full t)) := by
  by_cases hn : ∃ x, D.w D.full σ θ (t,x) = c
  · obtain ⟨x,hx⟩ := hn
    let H : Face D D.full := ⟨σ,θ,c,0,S,D.pos,Subset.rfl,⟨(t,x),hx,t.property⟩⟩
    exact h.sections H t t.property f hf h₆ h₂
  · push Not at hn
    rw [area_empty D σ θ hn,eLpNorm_measure_zero]
    simp

/-- The strictly upper triangular entries satisfy the coefficient bound with the same constant. -/
theorem upper_coefficients : D.Coefficients D.full (K * (M * ε)) where
  nonneg := mul_nonneg (zero_le_one.trans h.one_le_K)
    (mul_nonneg (zero_le_one.trans h.one_le_M) h.eps_nonneg)
  bound := coefficientSize_le.trans h.coefficients

theorem multiplier_condition : D.Multiplier D.full (M ^ 2 * ε) :=
  ⟨mul_nonneg (sq_nonneg M) h.eps_nonneg,h.multiplier⟩

/-- The two signed phases as functions of the point and the direction. -/
theorem phase (σ : Sign) : Phase A (D.metric D.full) (cutClock D.full.J) σ.val (jointPhase D σ) :=
  Phase.of_equation (V := Space) (D.slab D.full) (h.joint σ) σ.property
    (fun p θ => (D.phase D.full σ θ).slope_pos p) fun p θ => (D.phase D.full σ θ).signed p

end WaveData
end Curvature.Strichartz.FixedFace
