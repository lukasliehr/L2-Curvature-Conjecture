import Curvature.Sequence.Bundle.Norm.Contraction
import Curvature.Sequence.Bundle.Norm.Trace
import Curvature.Geometry.Distance.Basic

/-!
# Pointwise bundle pairings and contractions

For `st:sequence:bundle-setting` (3), a temporary orthonormal basis
computes the product metric on each fibre. The resulting fields
are independent of this choice. The derivative slots are first,
so contraction of a second derivative leaves the old slots in order.
-/

open Module MeasureTheory Set Bundle
open scoped ENNReal Manifold ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle

open Observer (OrthoFrame)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField 𝓘(ℝ,E) M} (hg : IsRiemannian 𝓘(ℝ,E) g)
    {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℝ (V p)]
    {p : M} {i : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ (TangentSpace 𝓘(ℝ,E) p)}

def frame (p : M) : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ,E) p) :=
  (hg.exists_ortho p).choose

theorem frame_ortho (p : M) : OrthoFrame (g p).toBilinForm (frame hg p) :=
  (hg.exists_ortho p).choose_spec

def pair (U W : Field E V i) (p : M) : ℝ := formPair (frame hg p) (U p) (W p)

def length (U : Field E V i) (p : M) : ℝ := formNorm (frame hg p) (U p)

def trace (U : Field E V (i+2)) : Field E V i :=
  fun p => formTrace (frame hg p) (U p)

def dTensor (χ : M → ℝ) (U : Field E V i) : Field E V (i+1) :=
  fun p => cotensor (mvfderiv 𝓘(ℝ,E) χ p).toLinearMap (U p)

theorem pair_in_frame (hb : OrthoFrame (g p).toBilinForm b) (U W : Field E V i) :
    pair hg U W p = formPair b (U p) (W p) :=
  formPair_independent (frame_ortho hg p) hb _ _

theorem length_in_frame (hb : OrthoFrame (g p).toBilinForm b) (U : Field E V i) :
    length hg U p = formNorm b (U p) :=
  formNorm_independent (frame_ortho hg p) hb _

theorem pair_sum (hb : OrthoFrame (g p).toBilinForm b) (U W : Field E V i) :
    pair hg U W p = ∑ a : Fin i → ι, ⟪U p (b ∘ a),W p (b ∘ a)⟫ := by
  rw [pair_in_frame hg hb,formPair_apply]

theorem length_sq (hb : OrthoFrame (g p).toBilinForm b) (U : Field E V i) :
    length hg U p ^ 2 = ∑ a : Fin i → ι, ‖U p (b ∘ a)‖ ^ 2 := by
  rw [length_in_frame hg hb,formNorm_sq]

theorem length_nonneg (U : Field E V i) (p : M) : 0 ≤ length hg U p := formNorm_nonneg _

theorem length_eq_zero (U : Field E V i) (p : M) : length hg U p = 0 ↔ U p = 0 :=
  formNorm_eq_zero _

theorem pair_self (U : Field E V i) (p : M) : pair hg U U p = length hg U p ^ 2 :=
  formPair_self _

theorem pair_bound (U W : Field E V i) (p : M) :
    |pair hg U W p| ≤ length hg U p * length hg W p :=
  formPair_bound _ _

theorem length_scalar (u : ∀ p : M, V p) (p : M) : length hg (scalar E u) p = ‖u p‖ := by
  apply (sq_eq_sq₀ (length_nonneg hg _ _) (norm_nonneg _)).mp
  rw [← pair_self,pair,formPair_zero,scalar_apply,real_inner_self_eq_norm_sq]

theorem trace_in_frame (hb : OrthoFrame (g p).toBilinForm b) (U : Field E V (i+2)) :
    trace hg U p = ∑ j, firstTwo (U p) (b j) (b j) :=
  formTrace_independent (frame_ortho hg p) hb _

theorem trace_apply (hb : OrthoFrame (g p).toBilinForm b) (U : Field E V (i+2))
    (v : Fin i → TangentSpace 𝓘(ℝ,E) p) :
    trace hg U p v = ∑ j, U p (Fin.cons (b j) (Fin.cons (b j) v)) := by
  rw [trace_in_frame hg hb,sum_apply]
  rfl

theorem trace_contract (b : Basis ι ℝ (TangentSpace 𝓘(ℝ,E) p)) (U : Field E V (i+2)) :
    trace hg U p = ∑ j, ∑ k, (LinearMap.BilinForm.toMatrix b (g p).toBilinForm)⁻¹ j k •
      firstTwo (U p) (b j) (b k) :=
  formTrace_contract (frame_ortho hg p) b _

theorem dTensor_pair (hb : OrthoFrame (g p).toBilinForm b)
    (χ : M → ℝ) (U : Field E V i) (W : Field E V (i+1)) :
    pair hg (dTensor χ U) W p =
      ∑ j, mvfderiv 𝓘(ℝ,E) χ p (b j) * formPair b (U p) ((W p).curryLeft (b j)) := by
  rw [pair_in_frame hg hb]
  exact formPair_cotensor _ _ _

theorem length_dTensor_sq (χ : M → ℝ) (U : Field E V i) (p : M) :
    length hg (dTensor χ U) p ^ 2 =
      mvfderiv 𝓘(ℝ,E) χ p (gradient 𝓘(ℝ,E) g χ p) * length hg U p ^ 2 := by
  have hb : OrthoFrame (hg.flat p).toLinearMap (frame hg p) := frame_ortho hg _
  have he : (hg.flat p).symm (mvfderiv 𝓘(ℝ,E) χ p).toLinearMap = gradient 𝓘(ℝ,E) g χ p := by
    apply (hg.flat p).injective
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.ext fun v => (hg.gradient_pairing χ p v).symm
  rw [← pair_self,← pair_self,pair,pair,dTensor,formPair_cotensors hb,he]
  rfl

theorem pair_contract (b : Basis ι ℝ (TangentSpace 𝓘(ℝ,E) p)) (U W : Field E V i) :
    pair hg U W p =
      ∑ a : Fin i → ι, ∑ d : Fin i → ι,
        (∏ k, (LinearMap.BilinForm.toMatrix b (g p).toBilinForm)⁻¹ (a k) (d k)) *
          ⟪U p (b ∘ a),W p (b ∘ d)⟫ :=
  formPair_contract (frame_ortho hg p) b _ _

theorem length_one (U : Field E V 1) (L : TangentSpace 𝓘(ℝ,E) p →ₗ[ℝ] V p)
    (hu : ∀ v, U p (fun _ => v) = L v) :
    letI : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ,E) p) := hg.tangentMetric
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) p),
      length hg U p = Current.mapLength e L := by
  letI : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ,E) p) := hg.tangentMetric
  intro e
  have he : OrthoFrame (g p).toBilinForm e.toBasis := by
    intro j k
    change g p (e j) (e k) = _
    refine (congrArg (fun g' : BilinearField 𝓘(ℝ,E) M => g' p (e j) (e k))
      hg.bundleMetric_inner).symm.trans ?_
    exact orthonormal_iff_ite.mp e.orthonormal _ _
  rw [length_in_frame hg he]
  exact one_length e L _ hu

end Curvature.Sequence.Bundle
