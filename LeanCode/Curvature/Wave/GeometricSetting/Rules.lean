import Curvature.Wave.GeometricSetting.Fields

/-!
# Component and product rules for the coordinate derivative

The pointwise rules for `st:wave:levi-civita` and
`st:wave:current-identity` hold equally for the one-sided derivatives.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section

namespace Curvature.Wave.CoordinateDomain
open CoordinateMetric

variable {d n : ℕ} {O : CoordinateDomain d} {p : Point d} {i : Fin (d+1)}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Point d → E} {a b : E} {r : Point d → ℝ} {u : ℝ}

theorem HasPartial.clm (h : O.HasPartial i f a p) (L : E →L[ℝ] F) :
    O.HasPartial i (fun q => L (f q)) (L a) p :=
  L.hasFDerivAt.comp_hasDerivWithinAt _ h

theorem HasPartial.neg (h : O.HasPartial i f a p) : O.HasPartial i (fun q => -f q) (-a) p :=
  HasDerivWithinAt.neg h

theorem HasPartial.sub (h : O.HasPartial i f a p) (k : O.HasPartial i g b p) :
    O.HasPartial i (fun q => f q - g q) (a-b) p :=
  HasDerivWithinAt.sub h k

theorem HasPartial.smul (h : O.HasPartial i r u p) (k : O.HasPartial i f a p) :
    O.HasPartial i (fun q => r q • f q) (r p • a + u • f p) p := by
  simpa only [curve_self] using! HasDerivWithinAt.smul h k

theorem HasPartial.smul_const (h : O.HasPartial i r u p) (x : E) :
    O.HasPartial i (fun q => r q • x) (u • x) p :=
  HasDerivWithinAt.smul_const h x

theorem HasPartial.div_const (h : O.HasPartial i r u p) (v : ℝ) :
    O.HasPartial i (fun q => r q / v) (u / v) p :=
  HasDerivWithinAt.div_const h v

theorem HasPartial.mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x y : Point d → R} {v w : R}
    (h : O.HasPartial i x v p) (k : O.HasPartial i y w p) :
    O.HasPartial i (fun q => x q * y q) (v * y p + x p * w) p := by
  simpa only [curve_self] using! HasDerivWithinAt.mul h k

theorem partial_sum {ι : Type*} [Fintype ι] {x : ι → Point d → E} {v : ι → E}
    (h : ∀ j, O.HasPartial i (x j) (v j) p) :
    O.HasPartial i (fun q => ∑ j, x j q) (∑ j, v j) p :=
  HasDerivWithinAt.fun_sum (A := fun j t => x j (curve i p t)) (fun j _ => h j)

variable {X Y : Point d → Vec n} {V W : Vec n} {A : Point d → Mat n} {B : Mat n}

theorem HasPartial.entry (h : O.HasPartial i X V p) (j : Fin n) :
    O.HasPartial i (fun q => X q j) (V j) p :=
  hasDerivWithinAt_pi.mp h j

theorem partial_vec (h : ∀ j, O.HasPartial i (fun q => X q j) (V j) p) :
    O.HasPartial i X V p :=
  hasDerivWithinAt_pi.mpr h

def matrixEntry (j k : Fin n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A j k
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem HasPartial.coeff (h : O.HasPartial i A B p) (j k : Fin n) :
    O.HasPartial i (fun q => A q j k) (B j k) p :=
  h.clm (matrixEntry j k)

theorem partial_mat (h : ∀ j k, O.HasPartial i (fun q => A q j k) (B j k) p) :
    O.HasPartial i A B p := by
  let L : (Fin n → Fin n → ℝ) →L[ℝ] Mat n :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hd : O.HasPartial i (fun q j k => A q j k) (fun j k => B j k) p :=
    hasDerivWithinAt_pi.mpr fun j => hasDerivWithinAt_pi.mpr (h j)
  exact hd.clm L

theorem HasPartial.dot (h : O.HasPartial i X V p) (k : O.HasPartial i Y W p) :
    O.HasPartial i (fun q => X q ⬝ᵥ Y q) (V ⬝ᵥ Y p + X p ⬝ᵥ W) p := by
  simp only [dotProduct,← Finset.sum_add_distrib]
  exact partial_sum (x := fun j q => X q j * Y q j) fun j => (h.entry j).mul (k.entry j)

theorem HasPartial.mulVec (h : O.HasPartial i A B p) (k : O.HasPartial i X V p) :
    O.HasPartial i (fun q => A q *ᵥ X q) (B *ᵥ X p + A p *ᵥ V) p :=
  partial_vec fun j => (partial_vec (X := fun q => A q j) (V := B j) (h.coeff j)).dot k

theorem HasPartial.outer (h : O.HasPartial i X V p) (k : O.HasPartial i Y W p) :
    O.HasPartial i (fun q => vecMulVec (X q) (Y q))
      (vecMulVec V (Y p) + vecMulVec (X p) W) p :=
  partial_mat fun j l => (h.entry j).mul (k.entry l)

theorem HasPartial.inv (h : O.HasPartial i A B p) (hu : (A p).det ≠ 0) :
    O.HasPartial i (fun q => (A q)⁻¹) (-(A p)⁻¹ * B * (A p)⁻¹) p := by
  obtain ⟨hc,he⟩ := Einstein.matrix_inverse_differential hu
  rw [← he]
  exact (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt_of_eq _ h
    (by rw [curve_self])

end Curvature.Wave.CoordinateDomain
