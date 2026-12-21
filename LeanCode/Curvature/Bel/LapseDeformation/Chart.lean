import Curvature.Geometry.VectorFields
import Curvature.Geometry.MetricExtension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Acceleration on an arbitrary coordinate side

Lemma 19.46 (`st:fd021-1:lapse-deformation`). Differentiate the
normal covector against constant test directions. The Hessian of
the clock and the Christoffel contribution cancel in the skew part.
The identities need only hold on the side of unique differentiation.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.LapseDeformation
open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {x : E}

private theorem agree (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s)
    {f g : E → F} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : f =ᶠ[𝓝[s] x] g) : fderiv ℝ f x = fderiv ℝ g x := by
  rw [← fderivWithin_eq_fderiv hs hf,← fderivWithin_eq_fderiv hs hg]
  exact he.fderivWithin_eq (he.eq_of_nhdsWithin hx)

theorem chart {g : E → Form E} {n t : E → ℝ} {T : E → E} {U : Set E}
    (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s) (hg : IsMetricOn g U) (hu : x ∈ U)
    (hd : DifferentiableAt ℝ T x) (hn : DifferentiableAt ℝ n x) (ht : ContDiffAt ℝ ∞ t x)
    (hp : 0 < n x)
    (hunit : ∀ᶠ y in 𝓝[s] x, g y (T y) (T y) = -1)
    (hflat : ∀ᶠ y in 𝓝[s] x, ∀ v, g y (T y) v = -n y * fderiv ℝ t y v)
    (X Z : E) (hz : fderiv ℝ t x Z = 0) :
    let D (v : E) := fderiv ℝ T x v + christoffel g x v (T x)
    g x (D X) (T x) = 0 ∧ g x (D (T x)) Z = (n x)⁻¹ * fderiv ℝ n x Z := by
  let D (v : E) := fderiv ℝ T x v + christoffel g x v (T x)
  have dg := (hg.smooth.contDiffAt (hg.isOpen.mem_nhds hu)).differentiableAt (by simp)
  have h₀ : fderiv ℝ (fun y => g y (T y) (T y)) x = 0 := by
    rw [agree hs hx ((dg.clm_apply hd).clm_apply hd)
      (differentiableAt_const (c := (-1 : ℝ))) hunit, fderiv_const_apply]
  have orth (v : E) : g x (D v) (T x) = 0 := by
    have hh := hg.vector_compatible hu v hd hd
    rw [h₀,zero_apply,hg.symm x hu (T x) _] at hh
    unfold D
    linarith only [hh]
  have h₂ : DifferentiableAt ℝ (fderiv ℝ t) x :=
    (ht.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have skew (v w : E) : g x (D v) w + g x (T x) (christoffel g x v w) =
      -fderiv ℝ n x v * fderiv ℝ t x w + -n x * fderiv ℝ (fderiv ℝ t) x v w := by
    have eq : (fun y => g y (T y) w) =ᶠ[𝓝[s] x] fun y => -n y * fderiv ℝ t y w :=
      hflat.mono fun _ hy => hy w
    have h₃ := h₂.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h₄ := hn.hasFDerivAt.neg.mul h₃
    have hh := hg.vector_compatible hu v hd (differentiableAt_const (c := w))
    rw [agree hs hx ((dg.clm_apply hd).clm_apply (differentiableAt_const w))
      h₄.differentiableAt eq,h₄.fderiv,fderiv_const_apply,zero_apply,zero_add] at hh
    simpa only [D,add_apply,smul_apply,smul_eq_mul,Pi.neg_apply,neg_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,zero_apply,map_zero,zero_add,add_zero,mul_comm,add_comm]
      using hh.symm
  have he := skew (T x) Z
  have hz' := skew Z (T x)
  have hsymm := ht.isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) (T x) Z
  have ht' : fderiv ℝ t x (T x) = (n x)⁻¹ := by
    have hh := hflat.self_of_nhdsWithin hx (T x)
    rw [hunit.self_of_nhdsWithin hx,neg_mul,neg_inj] at hh
    exact (mul_left_cancel₀ hp.ne' (hh.symm.trans (mul_inv_cancel₀ hp.ne').symm))
  rw [orth,hg.christoffel_symm hu Z (T x),ht'] at hz'
  rw [hz,hsymm] at he
  refine ⟨orth X,?_⟩
  change g x (D (T x)) Z = _
  linarith only [he,hz']

end Curvature.Bel.LapseDeformation
