import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.CapProducts.Coarea

/-!
# Fixed-cap integrals of observer tensors

Lemma `st:fd136-4:coarea` for complex covariant spacetime tensors with the observer length. The
components in the frame `T, E₁, E₂, E₃` of the input are an isometry at every point which commutes
with the integral, so that the estimates follow from those for arrays.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open Buffer Buffer.FixedData
open Initial.Differentiate (unit)
open PhaseSlab (size size_sq adapted_frame)

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {r : ℕ}

omit D in
/-- Complex covariant tensors of a fixed rank form a finite-dimensional complex space. -/
theorem tensor_finite (r : ℕ) : FiniteDimensional ℂ ((ℝ × Space) [×r]→L[ℝ] ℂ) := by
  obtain ⟨T,hT⟩ := Aggregation.Spectral.exists_retraction (r := r) (finBasis ℝ (ℝ × Space))
  exact FiniteDimensional.of_surjective
    (T : ((Fin r → Fin (finrank ℝ (ℝ × Space))) → ℂ) →ₗ[ℂ] ((ℝ × Space) [×r]→L[ℝ] ℂ))
    fun F => ⟨_,hT F⟩

/-- The components of a tensor in the observer frame `T, E₁, E₂, E₃`. -/
def frameArray (p : ℝ × Space) :
    ((ℝ × Space) [×r]→L[ℝ] ℂ) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin 4) where
  toFun F := WithLp.toLp 2 fun I => F fun i => D.frame.vec (I i) p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I =>
    (Aggregation.Spectral.value fun i => D.frame.vec (I i) p).continuous)

/-- The length of the array is the observer length. -/
theorem frameArray_norm {p : ℝ × Space} (hp : p ∈ region S) (F : (ℝ × Space) [×r]→L[ℝ] ℂ) :
    ‖frameArray D p F‖ = size D.slab p F := by
  obtain ⟨c,hc,ho⟩ := D.frame.exists_basis_at (p := p) hp.1
  obtain ⟨b,h0,hs,hb⟩ := adapted_frame D.slab (p := p) hp.1 ho
  have h1 : (fun i => D.frame.vec i p) = b := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h0.symm
    · rw [hs i,hc i]
      rfl
  refine (sq_eq_sq₀ (norm_nonneg _) (PhaseSlab.size_nonneg D.slab _)).mp ?_
  rw [size_sq D.slab (p := p) hp.1 hb,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact congrArg (fun e : Fin 4 → ℝ × Space => ‖F fun i => e (I i)‖^2) h1

/-- The frame is continuous on the slab. -/
theorem vec_measurable (i : Fin 4) : Measurable fun p : ↥(region S) => D.frame.vec i p := by
  have h1 := (vector_contDiff (D.frame.vec_smooth i)).continuousOn
  have h2 : ContinuousOn (D.frame.vec i) (region S) := h1
  exact h2.restrict.measurable

/-- The array of components of an amplitude is an amplitude. -/
theorem frameArray_amplitude {G : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℂ}
    (hG : D.Amplitude G) : D.Amplitude fun p θ => frameArray D p (G p θ) where
  borel := by
    have h2 : Continuous fun z : ((ℝ × Space) [×r]→L[ℝ] ℂ) × (Fin r → ℝ × Space) => z.1 z.2 :=
      continuous_eval
    have h3 (I : Fin r → Fin 4) : Measurable fun z : ↥(region S) × D.cap =>
        G z.1 z.2 fun i => D.frame.vec (I i) z.1 := by
      have h1 : Measurable fun z : ↥(region S) × D.cap => fun i => D.frame.vec (I i) z.1 :=
        measurable_pi_lambda _ fun i => (vec_measurable D (I i)).comp measurable_fst
      exact (h2.comp_stronglyMeasurable (hG.borel.prodMk h1.stronglyMeasurable)).measurable
    exact ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr h3)).stronglyMeasurable
  bounded p hp := by
    obtain ⟨C,hC⟩ := hG.bounded p hp
    refine ⟨‖(frameArray D p : ((ℝ × Space) [×r]→L[ℝ] ℂ) →L[ℂ] _)‖ * C,fun θ hθ => ?_⟩
    exact ((frameArray D p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC θ hθ) (norm_nonneg _))

/-- The components commute with the integral. -/
theorem frameArray_op {G : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℂ} (hG : D.Amplitude G)
    (g : D.Data) {p : ℝ × Space} (hp : p ∈ region S) :
    frameArray D p (D.op G g p) = D.op (fun p θ => frameArray D p (G p θ)) g p := by
  obtain ⟨f,H⟩ := D.spectral.exists_representative g
  rw [op_synthesis D hG H hp,op_synthesis D (frameArray_amplitude D hG) H hp]
  exact Aggregation.Spectral.synthesis_map (frameArray D p) (op_integrable D hG H hp)

/-- The observer length of an amplitude. -/
def lengths (G : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℂ) (p : ℝ × Space) (θ : Sphere) :
    ℝ≥0∞ := ENNReal.ofReal (size D.slab p (G p θ))

theorem frameArray_enorm {p : ℝ × Space} (hp : p ∈ region S) (F : (ℝ × Space) [×r]→L[ℝ] ℂ) :
    ‖frameArray D p F‖ₑ = ENNReal.ofReal (size D.slab p F) := by
  rw [← ofReal_norm,frameArray_norm D hp]

/-- Lemma `st:fd136-4:coarea` for observer tensors of rank `r`. The integral `A_G g` is absolutely
convergent and is computed with every representative, it is Borel on the slab and on every slice and
linear in the datum, and its observer length satisfies the coarea bounds. Infinite norms of the
amplitude are allowed. -/
theorem tensor_cap_coarea {G : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℂ}
    (hG : D.Amplitude G) :
    (∀ g f, D.spectral.Represents g f → ∀ p ∈ region S,
      IntegrableOn (fun ξ => (Complex.exp (Complex.I * ↑(‖ξ‖ * D.u (p.1,p.2,unit ξ))) * f ξ) •
        G p (unit ξ)) D.sector ∧
      D.op G g p = ∫ ξ in D.sector,
        (Complex.exp (Complex.I * ↑(‖ξ‖ * D.u (p.1,p.2,unit ξ))) * f ξ) • G p (unit ξ)) ∧
    (∀ g, StronglyMeasurable (fun p : ↥(region S) => D.op G g p) ∧
      ∀ t ∈ Icc 0 S, StronglyMeasurable fun x => D.op G g (t,x)) ∧
    (∀ p ∈ region S, ∀ (c : ℂ) (g g' : D.Data),
      D.op G (c • g + g') p = c • D.op G g p + D.op G g' p) ∧
    ∀ g, (∀ t ∈ Icc 0 S, D.sliceNorm t (fun p => ENNReal.ofReal (size D.slab p (D.op G g p))) ≤
        ENNReal.ofReal (coareaConst * 2^D.j * D.δ) * D.sectionNorm (lengths D G) * ‖g‖ₑ) ∧
      D.bulkNorm (fun p => ENNReal.ofReal (size D.slab p (D.op G g p))) ≤
        D.flatNorm (fun p => ENNReal.ofReal (size D.slab p (D.op G g p))) ∧
      D.flatNorm (fun p => ENNReal.ofReal (size D.slab p (D.op G g p))) ≤
        ENNReal.ofReal (coareaConst * 2^D.j * D.δ) * D.faceNorm (lengths D G) * ‖g‖ₑ := by
  haveI := tensor_finite r
  obtain ⟨h3,h4,h5,-⟩ := cap_coarea D hG
  refine ⟨h3,h4,h5,fun g => ?_⟩
  have hA := frameArray_amplitude D hG
  have h1 : ∀ p ∈ region S, ENNReal.ofReal (size D.slab p (D.op G g p)) =
      ‖D.op (fun p θ => frameArray D p (G p θ)) g p‖ₑ := fun p hp => by
    rw [← frameArray_op D hG g hp,frameArray_enorm D hp]
  have h2 : ∀ p ∈ region S, ∀ θ ∈ D.cap, ‖frameArray D p (G p θ)‖ₑ = lengths D G p θ :=
    fun p hp θ _ => frameArray_enorm D hp _
  refine ⟨fun t ht => ?_,bulk_le_flat D _,?_⟩
  · rw [sliceNorm_congr D ht h1,← sectionNorm_congr D h2]
    exact slice_bound D hA g ht
  · rw [flatNorm_congr D h1,← faceNorm_congr D h2]
    exact flat_bound D hA g

end Curvature.Optical.CapProducts
