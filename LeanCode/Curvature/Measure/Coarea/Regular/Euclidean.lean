import Curvature.Measure.Coarea.Regular.Global
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Regular coarea in Euclidean space

Theorem 30.14 (`sc:coarea:regular-level`), part (iii). The metric
volume is Lebesgue measure and the intrinsic gradient agrees with
the inner-product-space gradient. Keep the induced Riemannian
measure on the actual level subtype.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Coarea.RegularLevel

variable {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem euclidean_gradient (u : X → ℝ) (p : X) :
    Curvature.gradient I (euclideanField X) u p = _root_.gradient u p := by
  refine (euclideanField_smooth.gradient_unique u (p := p) (_root_.gradient u p : X) ?_).symm
  intro v
  rw [mvfderiv,mfderiv_eq_fderiv]
  exact inner_gradient_left (F := X) (f := u) (x := p) (y := v)

theorem euclidean (hn : 2 ≤ n) (hu : ContDiff ℝ ∞ u)
    (hd : ∀ p, _root_.gradient u p ≠ 0) :
    RegularLevel (euclideanField X) univ u := by
  refine ⟨by rwa [finrank_euclideanSpace_fin],⟨euclideanField_smooth,?_⟩,
    isOpen_univ,hu.contMDiff.contMDiffOn,?_⟩
  · intro p v hv
    change 0 < @inner ℝ X _ v v
    exact (show ∀ z : X, z ≠ 0 → 0 < ⟪z,z⟫ from fun _ hz => real_inner_self_pos.mpr hz) v hv
  · intro p _ he
    apply hd p
    have hh := euclideanField_smooth.gradient_unique u (p := p) 0 (by
      intro v; rw [map_zero,zero_apply,he,zero_apply])
    exact (euclidean_gradient u p).symm.trans hh.symm

theorem euclidean_lapse (h : RegularLevel (euclideanField X) univ u) (p : X) :
    h.lapse p = ‖_root_.gradient u p‖⁻¹ := by
  rw [lapse,Initial.LocalLevels.lapse,euclidean_gradient]
  change (Real.sqrt ⟪_root_.gradient u p,_root_.gradient u p⟫)⁻¹ = _
  rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem euclidean_coarea (hn : 2 ≤ n) (hu : ContDiff ℝ ∞ u)
    (hd : ∀ p, _root_.gradient u p ≠ 0) {f : X → ℝ≥0∞} (hf : Measurable f) :
    let h := euclidean hn hu hd
    Measurable (fun s : ℝ => ∫⁻ p : level univ u s, f p.val *
      ENNReal.ofReal ‖_root_.gradient u p.val‖⁻¹ ∂h.area s) ∧
    (∫⁻ p, f p) = ∫⁻ s : ℝ, ∫⁻ p : level univ u s, f p.val *
      ENNReal.ofReal ‖_root_.gradient u p.val‖⁻¹ ∂h.area s := by
  let h := euclidean hn hu hd
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  have he : h.metric.volumeMeasure a = volume := euclidean_volumeMeasure a
  simpa only [he,Measure.restrict_univ,euclidean_lapse] using h.coarea a hf

theorem euclidean_coarea_complex (hn : 2 ≤ n) (hu : ContDiff ℝ ∞ u)
    (hd : ∀ p, _root_.gradient u p ≠ 0) {f : X → ℂ}
    (hf : Measurable f) (hi : Integrable f volume) :
    let h := euclidean hn hu hd
    let G := fun s : ℝ => ∫ p : level univ u s,
      ‖_root_.gradient u p.val‖⁻¹ • f p.val ∂h.area s
    (∀ᵐ s ∂volume, (∫⁻ p : level univ u s, ‖f p.val‖ₑ *
      ENNReal.ofReal ‖_root_.gradient u p.val‖⁻¹ ∂h.area s) < ⊤) ∧
    Measurable G ∧ Integrable G volume ∧ (∫ p, f p) = ∫ s, G s := by
  let h := euclidean hn hu hd
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  have he : h.metric.volumeMeasure a = volume := euclidean_volumeMeasure a
  have ht : IntegrableOn f univ (h.metric.volumeMeasure a) := by
    rwa [he,integrableOn_univ]
  simpa only [he,Measure.restrict_univ,euclidean_lapse] using (h.coarea_complex a hf ht).2

end Curvature.Coarea.RegularLevel
