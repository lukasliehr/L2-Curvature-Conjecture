import Curvature.Hypersurface.Contractions

/-!
# Spacelike hypersurfaces in the timelike normal convention

Lemma 10.36 (`st:geometry:splitting`) and Proposition 10.37
(`sc:geometry:gauss-codazzi`). The normal has squared length $-1$.
The signed formulas of Lemma 10.35 therefore give the signs below.
-/

open Filter Module Set IsManifold Manifold Bundle
open scoped ContDiff Manifold Topology

namespace Curvature.Hypersurface.Embedded

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {j : M → N} {g : BilinearField 𝓘(ℝ, F) N} {p : M}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ, F) (j p)}
    (h : Embedded (E := E) g j T (-1))

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem form_eq_secondForm : h.form = secondForm I J h.ambient j T := rfl

theorem spacelike_normal (p : M) (u : TangentSpace I p) :
    derivativeAlong I J h.ambient j T p u = -mfderiv I J j p (h.shape p u) := by
  rw [h.normal_derivative, neg_one_smul]

theorem spacelike_tangent {Y : TangentField E M} (hY : ContMDiffAt I (I).tangent ∞ (T% Y) p)
    (u : TangentSpace I p) :
    derivativeAlong I J h.ambient j (lifted j Y) p u =
      mfderiv I J j p (h.induced.toSmoothMetric.vectorDerivative Y p u) -
        secondForm I J h.ambient j T p u (Y p) • T p :=
  h.tangent_derivative hY u

/-- The normal projection equals the lifted intrinsic covariant derivative.
The second assertion gives the connection laws on every open domain. -/
theorem projected_connection {Y : TangentField E M}
    (hY : ContMDiffAt I (I).tangent ∞ (T% Y) p) (u : TangentSpace I p) :
    projection J g j T p (derivativeAlong I J h.ambient j (lifted j Y) p u) =
      mfderiv I J j p (h.induced.toSmoothMetric.vectorDerivative Y p u) ∧
    ∀ D : Set M, IsOpen D →
      IsLeviCivitaOn h.induced.toSmoothMetric.cov (inducedField I J j g) D := by
  refine ⟨?_, fun _ ho => h.induced.toSmoothMetric.isLeviCivitaOn ho⟩
  have hn (w : TangentSpace I p) : g (j p) (mfderiv I J j p w) (T p) = 0 :=
    (h.ambient.symm _ _ _).trans (h.normal p w)
  rw [projection, h.tangent_derivative hY, map_sub, sub_apply, map_smul, smul_apply, hn,
    smul_eq_mul, h.unit, mul_neg_one, zero_sub, neg_neg, sub_add_cancel]

theorem spacelike_gauss (p : M) (u v z w : TangentSpace I p) :
    h.ambient.four (j p) (mfderiv I J j p u) (mfderiv I J j p v)
      (mfderiv I J j p z) (mfderiv I J j p w) =
      h.induced.toSmoothMetric.four p u v z w +
        h.form p u z * h.form p v w - h.form p u w * h.form p v z := by
  rw [h.gauss]
  ring

theorem spacelike_codazzi (p : M) (u v z : TangentSpace I p) :
    h.ambient.four (j p) (mfderiv I J j p u) (mfderiv I J j p v)
      (mfderiv I J j p z) (T p) =
      -h.derivative p u v z + h.derivative p v u z := by
  rw [h.codazzi]
  ring

theorem spacelike_ricci (p : M) (v w : TangentSpace I p) :
    h.induced.toSmoothMetric.ricciValue p v w =
      h.ambient.ricciValue (j p) (mfderiv I J j p v) (mfderiv I J j p w) +
        h.electric p v w - h.mean p * h.form p v w + h.form p v (h.shape p w) := by
  rw [h.ricci_formula]
  ring

theorem hamiltonian (p : M) :
    h.induced.toSmoothMetric.scalar p + h.mean p ^ 2 - h.normSq p =
      h.ambient.scalar (j p) + 2 * h.ambient.ricciValue (j p) (T p) (T p) := by
  linarith only [h.scalar_formula p]

theorem spacelike_momentum (p : M) (v : TangentSpace I p) :
    h.divergence p v - mvfderiv I h.mean p v =
      -h.ambient.ricciValue (j p) (T p) (mfderiv I J j p v) := by
  rw [h.momentum, neg_one_mul]

/-- The component identity for any three frame vectors, in fact for
arbitrary tangent vectors. -/
theorem codazzi_pair (p : M) (u v z : TangentSpace I p) :
    h.derivative p u v z - h.derivative p v u z =
      -h.ambient.four (j p) (mfderiv I J j p u) (mfderiv I J j p v)
        (mfderiv I J j p z) (T p) ∧
    h.derivative p u v z - h.derivative p v u z =
      -h.ambient.four (j p) (mfderiv I J j p z) (T p)
        (mfderiv I J j p u) (mfderiv I J j p v) := by
  rw [h.ambient.pair_symmetry (mfderiv I J j p z) (T p),
    h.codazzi, neg_one_mul, neg_neg]
  exact ⟨rfl, rfl⟩

end Curvature.Hypersurface.Embedded
