import Curvature.Hypersurface
import Curvature.Hypersurface.Frames

/-!
# Riemannian Gauss and Codazzi equations

Proposition 10.38 (`st:geometry:riemannian-gauss`). The normal
has squared length +1 and the second form pairs its positive
ambient derivative against a tangent vector. The scalar formula
uses the convention in which the first and third slots are traced.
-/

open Filter Module Set IsManifold Manifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)

/-- This identity is independent of the oriented choice of frame. -/
theorem IsRiemannian.scalar_two {γ : BilinearField I M} (h : IsRiemannian I γ)
    {p : M} (e : Basis (Fin 2) ℝ (TangentSpace I p)) (he : Observer.OrthoFrame (γ p).toBilinForm e) :
    h.toSmoothMetric.scalar p = 2 * h.toSmoothMetric.four p (e 0) (e 1) (e 0) (e 1) := by
  let H := h.toSmoothMetric
  obtain ⟨hr,hs⟩ := H.signed_traces (ε := fun _ : Fin 2 => 1) (b := e)
    (fun _ => one_mul 1) he
  have hd (i : Fin 2) : H.four p (e i) (e i) (e i) (e i) = 0 := by
    linarith only [H.four_swap_first (e i) (e i) (e i) (e i)]
  have hx : H.four p (e 1) (e 0) (e 1) (e 0) = H.four p (e 0) (e 1) (e 0) (e 1) := by
    rw [H.four_swap_first (e 1),H.four_swap_last (e 0) (e 1),neg_neg]
  change H.scalar p = 2 * H.four p _ _ _ _
  rw [hs]
  simp only [Fin.sum_univ_two,one_mul,hr,hd,hx,two_mul,zero_add,add_zero]

namespace Hypersurface.Embedded

variable {j : M → N} {g : BilinearField 𝓘(ℝ,F) N}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ,F) (j p)}

/-- The ambient positive metric supplies the positivity required
by the signed Gauss theorem. Smoothness of the normal is expressed
in all adapted charts of the inclusion, as in Definition 10.34. -/
theorem ofRiemannian (hg : IsRiemannian J g) (hj : IsSmoothEmbedding I J ∞ j)
    (hd : finrank ℝ F = finrank ℝ E + 1)
    (hs : ∀ A : Adapted E F j, ContDiffOn ℝ ∞ (A.coords T) A.χ.target)
    (hu : ∀ p, g (j p) (T p) (T p) = 1)
    (hn : ∀ p u, g (j p) (T p) (mfderiv I J j p u) = 0) :
    Curvature.Hypersurface.Embedded (E := E) g j T (1 : ℝ) :=
  ⟨hg.toSmoothMetric,hj,hd,one_mul _,(smooth_embedded_metric_of_positive
    hg.toSmoothMetric hj hg.positive).2,hs,hu,hn⟩

variable (h : Curvature.Hypersurface.Embedded (E := E) g j T (1 : ℝ))

theorem riemannian_regular {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    Tensor.RegularOn b ∞ (Tensor.ofFormField h.form) univ ∧
      ∀ p : M, ∀ u v : TangentSpace I p, h.form p u v = h.form p v u :=
  ⟨h.form_tensor b,h.form_symm⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem riemannian_form (p : M) (u v : TangentSpace I p) :
    h.form p u v =
      g (j p) (derivativeAlong I J h.ambient j T p u) (mfderiv I J j p v) := by
  rw [form,signedForm_apply,one_mul]

theorem riemannian_gauss (p : M) (u v z w : TangentSpace I p) :
    h.induced.toSmoothMetric.four p u v z w =
      h.ambient.four (j p) (mfderiv I J j p u) (mfderiv I J j p v)
        (mfderiv I J j p z) (mfderiv I J j p w) +
      h.form p u z * h.form p v w - h.form p u w * h.form p v z := by
  rw [h.gauss]
  ring

theorem riemannian_codazzi (p : M) (u v z : TangentSpace I p) :
    h.ambient.four (j p) (mfderiv I J j p u) (mfderiv I J j p v) (mfderiv I J j p z) (T p) =
      h.derivative p u v z - h.derivative p v u z := by
  rw [h.codazzi,one_mul]

theorem riemannian_scalar (p : M) :
    h.induced.toSmoothMetric.scalar p - h.mean p ^ 2 + h.normSq p =
      h.ambient.scalar (j p) - 2 * h.ambient.ricciValue (j p) (T p) (T p) := by
  linarith only [h.scalar_formula p]

theorem riemannian_surface {p : M} (e : Basis (Fin 2) ℝ (TangentSpace I p))
    (he : Observer.OrthoFrame (inducedField I J j g p).toBilinForm e) :
    2 * h.induced.toSmoothMetric.four p (e 0) (e 1) (e 0) (e 1) -
      h.mean p ^ 2 + h.normSq p =
      h.ambient.scalar (j p) - 2 * h.ambient.ricciValue (j p) (T p) (T p) := by
  rw [← h.induced.scalar_two e he,h.riemannian_scalar]

end Hypersurface.Embedded
end Curvature
