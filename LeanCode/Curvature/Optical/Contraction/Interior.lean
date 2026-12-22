import Curvature.Optical.Contraction.Fibre
import Curvature.Optical.Negative.Evolution.Algebra
import Curvature.Optical.SignedRiccati

/-!
# Curvature contractions for a negative-time phase

Evaluation on arbitrary tangent vectors of the section, with the
incoming generator B in the acted-on slot of the first formula.
-/

open Module Set TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation Contraction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

theorem curvature_value (x y z w : TangentSpace A p) :
    letI := tangent_finite A p
    Bel.value (a.smooth.curvatureTensor p) x y z w = a.smooth.four p x y z w := by
  letI := tangent_finite A p
  rw [Bel.value,Tensor.covariant_apply,a.smooth.curvatureTensor_apply]
  rfl
  exact Fin.elim0

include f in
theorem weyl (p : I × M) :
    letI := tangent_finite A p
    Bel.IsWeyl (a.smooth.flat p) (a.smooth.curvatureTensor p) := by
  letI := tangent_finite A p
  obtain ⟨b,hb⟩ := Bel.lorentz_frame a.lorentzian f.dimension_four p
  exact ScreenAlgebra.weyl_at a.lorentzian hb (f.vacuum p)

def sigma (p : I × M) (o : Orientation ℝ (TangentSpace A p) Slot) : ℝ :=
  letI := tangent_finite A p
  scalar (f.screen.fibre p) (Bel.leftDual (a.smooth.flat p) o (a.smooth.curvatureTensor p))

theorem scalar_eq (p : I × M) :
    letI := tangent_finite A p
    scalar (f.screen.fibre p) (a.smooth.curvatureTensor p) = f.rho p := by
  letI := tangent_finite A p
  rw [scalar,curvature_value,rho]
  change 1 / 4 * a.smooth.four p (f.B p) (f.L p) (f.B p) (f.L p) = _
  ring

theorem curvature_contraction (hp : p ∈ O) {e : Basis (Fin 2) ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e)
    {o : Orientation ℝ (TangentSpace A p) Slot}
    (ho : Bel.volume (a.smooth.flat p) o ![a.T p,f.V p,(e 0).val,(e 1).val] = 1)
    (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.metric p (a.smooth.mixed p x.val (f.L p) (f.B p)) y.val =
      curvatureMap (f.screen.fibre p) o (f.rho p) (f.sigma p o) x y ∧
    a.metric p (a.smooth.mixed p x.val (f.L p) (f.L p)) y.val =
      bilinear (f.alpha p) x.val y.val := by
  letI := tangent_finite A p
  have hd : finrank ℝ (TangentSpace A p) = 4 :=
    (tangent_finrank (I := A) p).trans f.dimension_four
  have h := contraction (f.screen.validAt hp) he hd ho (f.weyl p) x y
  rw [f.scalar_eq,curvature_value,curvature_value,curvature_value] at h
  rw [← a.smooth.lower_mixed,← a.smooth.lower_mixed,f.alpha_apply]
  exact h

end Curvature.Optical.Negative
