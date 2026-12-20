import Curvature.Geometry.CurvatureTransport
import Mathlib.Analysis.Calculus.VectorField

/-!
# Vector fields in an open chart

Verify the connection laws of `st:geometry:connection-def` and identify the
coordinate curvature with the commutator in `st:geometry:curvature-def`.
-/

open Set VectorField
open scoped ContDiff

noncomputable section

namespace Curvature.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {s U : Set E} {V : Set F} {X Y Z : E → E}
    {g : E → Lin E (Lin E ℝ)} {h : F → Lin F (Lin F ℝ)}
    {Γ : E → Lin E (Lin E E)}

/-- `sc:geometry:covariant-vector`, with the direction field first. -/
def vectorDeriv (Γ : E → Lin E (Lin E E)) (X Y : E → E) (x : E) : E :=
  fderiv ℝ Y x (X x) + Γ x (X x) (Y x)

theorem contDiffOn_vectorDeriv (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (vectorDeriv Γ X Y) U :=
  ((hY.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply hX).add
    ((hΓ.clm_apply hX).clm_apply hY)

theorem vectorDeriv_smul_add (Γ : E → Lin E (Lin E E)) (X X' Y : E → E) (f : E → ℝ) :
    vectorDeriv Γ (f • X + X') Y x =
      f x • vectorDeriv Γ X Y x + vectorDeriv Γ X' Y x := by
  simp only [vectorDeriv, Pi.add_apply, Pi.smul_apply', map_add, map_smul, add_apply,
    smul_apply, smul_add]
  abel

theorem vectorDeriv_add_smul (Γ : E → Lin E (Lin E E)) (X : E → E) {Y' : E → E}
    (hY : DifferentiableAt ℝ Y x) (hY' : DifferentiableAt ℝ Y' x) (c : ℝ) :
    vectorDeriv Γ X (Y + c • Y') x =
      vectorDeriv Γ X Y x + c • vectorDeriv Γ X Y' x := by
  simp only [vectorDeriv, fderiv_add hY (hY'.const_smul c), fderiv_const_smul hY',
    Pi.add_apply, Pi.smul_apply, map_add, map_smul, add_apply, smul_apply, smul_add]
  abel

theorem vectorDeriv_leibniz (Γ : E → Lin E (Lin E E)) (X : E → E) {f : E → ℝ}
    (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) :
    vectorDeriv Γ X (f • Y) x =
      fderiv ℝ f x (X x) • Y x + f x • vectorDeriv Γ X Y x := by
  simp only [vectorDeriv, fderiv_smul hf hY, Pi.smul_apply', add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_smul, smul_add]
  abel

theorem IsMetricOn.torsion_free (hg : IsMetricOn g U) (hx : x ∈ U) (X Y : E → E) :
    vectorDeriv (christoffel g) X Y x - vectorDeriv (christoffel g) Y X x =
      lieBracket ℝ X Y x := by
  rw [vectorDeriv, vectorDeriv, lieBracket_eq, hg.christoffel_symm hx (X x)]
  exact add_sub_add_right_eq_sub _ _ _

theorem IsMetricOn.vector_compatible (hg : IsMetricOn g U) (hx : x ∈ U) (u : E)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    fderiv ℝ (fun y => g y (Y y) (Z y)) x u =
      g x (fderiv ℝ Y x u + christoffel g x u (Y x)) (Z x) +
        g x (Y x) (fderiv ℝ Z x u + christoffel g x u (Z x)) := by
  have hdg := (hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd := (hdg.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    hg.compatible hx]
  abel

/-- The transformation law for vector derivatives under the chart change,
with all equalities of field values required only on the allowed side. -/
theorem MetricPullbackOn.vectorDeriv_map [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} (P : MetricPullbackOn f g h s U V)
    {X' Y' : F → F} (hX : ∀ y ∈ s, fderiv ℝ f y (X y) = X' (f y))
    (hY : ∀ y ∈ s, fderiv ℝ f y (Y y) = Y' (f y))
    (hx : x ∈ s) (hdY : DifferentiableAt ℝ Y x) (hdY' : DifferentiableAt ℝ Y' (f x)) :
    fderiv ℝ f x (vectorDeriv (christoffel g) X Y x) =
      vectorDeriv (christoffel h) X' Y' (f x) := by
  have hdf := ((P.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hddf := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have he := hasFDerivAt_unique_on (P.unique x hx) hx (hddf.clm_apply hdY.hasFDerivAt)
    (hdY'.hasFDerivAt.comp x hdf) hY
  have he' : fderiv ℝ f x (fderiv ℝ Y x (X x)) + fderiv ℝ (fderiv ℝ f) x (X x) (Y x) =
      fderiv ℝ Y' (f x) (fderiv ℝ f x (X x)) := DFunLike.congr_fun he (X x)
  rw [vectorDeriv, vectorDeriv, map_add, P.christoffel_map hx, ← add_assoc, he', hX x hx, hY x hx]

theorem fderiv_vectorDeriv_apply (hΓ : DifferentiableAt ℝ Γ x)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x)
    (hZ' : DifferentiableAt ℝ (fderiv ℝ Z) x) (u : E) :
    fderiv ℝ (vectorDeriv Γ Y Z) x u =
      (fderiv ℝ Z x (fderiv ℝ Y x u) + fderiv ℝ (fderiv ℝ Z) x u (Y x)) +
      (Γ x (Y x) (fderiv ℝ Z x u) +
        (Γ x (fderiv ℝ Y x u) (Z x) + fderiv ℝ Γ x u (Y x) (Z x))) := by
  have hd := (hZ'.hasFDerivAt.clm_apply hY.hasFDerivAt).add
    ((hΓ.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt)
  exact DFunLike.congr_fun hd.fderiv u

/-- `st:geometry:curvature-tensor`. Derivatives of the three vector fields cancel
in the commutator. The formula works for any differentiable connection coefficients. -/
theorem curvatureOp_eq_commutator (hΓ : DifferentiableAt ℝ Γ x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hZ : ContDiffAt ℝ 2 Z x) :
    curvatureOp Γ x (X x) (Y x) (Z x) =
      vectorDeriv Γ X (vectorDeriv Γ Y Z) x - vectorDeriv Γ Y (vectorDeriv Γ X Z) x -
        vectorDeriv Γ (lieBracket ℝ X Y) Z x := by
  have hdZ := hZ.differentiableAt (by norm_num)
  have hddZ := (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm := hZ.isSymmSndFDerivAt (by simp) (Y x) (X x)
  have hstep (A B : E → E) : vectorDeriv Γ A B x =
      fderiv ℝ B x (A x) + Γ x (A x) (B x) := rfl
  rw [curvatureOp_apply, hstep X (vectorDeriv Γ Y Z), hstep Y (vectorDeriv Γ X Z),
    fderiv_vectorDeriv_apply hΓ hY hdZ hddZ, fderiv_vectorDeriv_apply hΓ hX hdZ hddZ, hsymm]
  simp only [vectorDeriv, lieBracket_eq, map_sub, sub_apply, map_add]
  abel

end Curvature.Chart
