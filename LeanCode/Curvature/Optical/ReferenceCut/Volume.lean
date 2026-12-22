import Curvature.Measure.MetricWeights
import Curvature.Optical.NormalizedPhase.SliceRiemannian

/-!
# The spacetime volume of a normal product

For Lemma `st:fd119-1:reference-cut`. In the coordinates `(t,x)` the Gram matrix of
`-n²dt² + g` is block diagonal, so the positive density is `n(det g)^{1/2}`. Integration over
the time interval first gives `d𝓜 = n dt dμ_{g(t)}` with the Riemannian volume of each slice.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalizedPhase.Product

open Angular (Space)
open NormalData (Event)

local notation "S" => 𝓘(ℝ,Space)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I)

/-- The coordinate vectors `∂_t, ∂_1, ∂_2, ∂_3`. -/
def axis : Unit ⊕ Fin 3 → Event := Sum.elim (fun _ => (1,0)) fun i => (0,b₃ i)

/-- The density of the positive volume of `𝐠` in the coordinates `(t,x)`. -/
def density (p : Event) : ℝ := √|(Matrix.of fun i j => P.metric p (axis i) (axis j)).det|

theorem h_entries (p : Event) (i j : Fin 3) : P.h p (b₃ i) (b₃ j) = P.g p i j := by
  rw [h_form,NormalData.bilinear_eq]
  simp

/-- The density of the volume of g(t) in the coordinates x is `(det g)^{1/2}`. -/
theorem slice_weight (t : ℝ) (x : Space) :
    MetricWeights.weight (fun x : Space => P.h (t,x) : BilinearField S Space) x =
      √(P.g (t,x)).det := by
  have h : MetricWeights.matrix (fun x : Space => P.h (t,x) : BilinearField S Space) x =
      P.g (t,x) := by
    ext i j
    rw [MetricWeights.matrix,Chart.gram_apply]
    exact P.h_entries (t,x) i j
  rw [MetricWeights.weight,h]

theorem det_pos {p : Event} (hp : p ∈ P.slab) : 0 < (P.g p).det := by
  have h := gram_det_positive (b₃).toBasis (P.h p).toBilinForm (P.h_symm hp) (P.h_pos hp)
  have he : LinearMap.BilinForm.toMatrix (b₃).toBasis (P.h p).toBilinForm = P.g p := by
    ext i j
    exact (Chart.gram_apply (P.h p) (b₃).toBasis i j).trans (P.h_entries p i j)
  rwa [he] at h

theorem density_eq {p : Event} (hp : p ∈ P.slab) : P.density p = P.n p * √(P.g p).det := by
  have hb : (Matrix.of fun i j => P.metric p (axis i) (axis j)) =
      Matrix.fromBlocks (Matrix.of fun _ _ => -(P.n p)^2) 0 0 (P.g p) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.of_apply,metric_apply,axis,Sum.elim_inl,Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂,h_entries] <;> simp
  rw [density,hb,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique,Matrix.of_apply,abs_mul,abs_neg,
    abs_of_nonneg (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (P.n_pos hp).le,
    abs_of_pos (P.det_pos hp)]

theorem density_continuous : ContinuousOn P.density P.slab := by
  have hd : ContinuousOn (fun p => (P.g p).det) P.slab :=
    (Continuous.matrix_det continuous_id).comp_continuousOn P.smooth_g.smooth.continuousOn
  exact (P.smooth_n_on.continuousOn.mul hd.sqrt).congr fun p hp => P.density_eq hp

/-- The volume identity `d𝓜 = n dt dμ_{g(t)}` over any measurable set of times. -/
theorem spacetime_volume {K : Set ℝ} (hm : MeasurableSet K) (hK : K ⊆ I) {f : Event → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p in K ×ˢ (univ : Set Space), f p * ENNReal.ofReal (P.density p) =
      ∫⁻ t in K, ∫⁻ x, f (t,x) * ENNReal.ofReal (P.n (t,x))
        ∂MetricWeights.measure (fun x : Space => P.h (t,x) : BilinearField S Space) := by
  have hs : K ×ˢ (univ : Set Space) ⊆ P.slab := prod_mono hK Subset.rfl
  have hd : AEMeasurable (fun p => f p * ENNReal.ofReal (P.density p))
      (volume.restrict (K ×ˢ (univ : Set Space))) :=
    hf.aemeasurable.mul ((P.density_continuous.mono hs).aemeasurable
      (hm.prod MeasurableSet.univ)).ennreal_ofReal
  have hr : volume.restrict (K ×ˢ (univ : Set Space)) =
      (volume.restrict K).prod (volume : Measure Space) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  rw [hr] at hd ⊢
  rw [lintegral_prod _ hd]
  refine setLIntegral_congr_fun hm fun t ht => ?_
  have hn : Measurable fun x : Space => f (t,x) * ENNReal.ofReal (P.n (t,x)) :=
    (hf.comp measurable_prodMk_left).mul
      (P.smooth_n.spatial (hK ht)).continuous.measurable.ennreal_ofReal
  have hw : Measurable fun x : Space => ENNReal.ofReal
      (MetricWeights.weight (fun x : Space => P.h (t,x) : BilinearField S Space) x) :=
    (MetricWeights.weight_continuous (P.slice_riemannian (hK ht))).measurable.ennreal_ofReal
  rw [MetricWeights.measure,lintegral_withDensity_eq_lintegral_mul _ hw hn]
  refine lintegral_congr fun x => ?_
  have hp : ((t,x) : Event) ∈ P.slab := ⟨hK ht,mem_univ _⟩
  rw [Pi.mul_apply,slice_weight,P.density_eq hp,ENNReal.ofReal_mul (P.n_pos hp).le]
  ring

/-- The measure of a slice in the volume identity is the Riemannian volume of g(t). -/
theorem slice_volume {t : ℝ} (ht : t ∈ I) : (P.slice_riemannian ht).volumeMeasure b₃ =
    MetricWeights.measure (fun x : Space => P.h (t,x) : BilinearField S Space) :=
  MetricWeights.volume_eq (P.slice_riemannian ht)

end Curvature.Optical.NormalizedPhase.Product
