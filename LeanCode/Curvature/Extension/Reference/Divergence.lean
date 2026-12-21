import Curvature.Extension.Reference.Coordinates

/-!
# The divergence in the Cartesian labels

Part 19, `st:reference-Rendall:setting`. The manifold definition
contracts the derivative against the last slot of the second form.
Transpose its two old slots before differentiating to obtain the
Cartesian formula used in the extension.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Manifold Topology
noncomputable section

namespace Curvature.Extension.Classical.Cartesian

open Atlas
local notation "I" => 𝓘(ℝ, X)
local notation "χ" => OpenPartialHomeomorph.refl X

variable {g k : X → Sym}

private theorem transpose (k : X → Sym) (J : Fin 2 → Spatial) :
    Tensor.inChart Initial.basis χ (Tensor.ofFormField (Final.metricField k)) Fin.elim0 J =
      fun x => matrixField k x (J 1) (J 0) := by
  funext x
  rw [Tensor.inChart_ofFormField _ chart _ _ _ (show x ∈ (χ).target from trivial),
    coefficients_eq, show Initial.basis (J 0) = _ from RicciCoordinates.basis_apply (J 0),
    show Initial.basis (J 1) = _ from RicciCoordinates.basis_apply (J 1),
    RicciCoordinates.field, RicciCoordinates.form_axis]
  exact ((mem_Sym _).mp (k x).property).apply _ _

theorem covariant (hg : IsRiemannian I (Final.metricField g)) (hk : ContDiff ℝ ∞ k)
    (h : Einstein.ConstraintFields.Patch univ (matrixField g) (matrixField k))
    (x : X) (i j l : Spatial) :
    Tensor.components (basis x) 0 3
      (Tensor.covariantDerivative Initial.basis hg.toSmoothMetric
        (Tensor.ofFormField (Final.metricField k)) x) (Fin.elim0, ![i,j,l]) =
      Einstein.ConstraintFields.covariant (matrixField g) (matrixField k) i l j x := by
  have hx : x ∈ (χ).source := trivial
  have hs := (Tensor.regularOn_ofFormField_iff Initial.basis).mpr (entries hk)
  have he := Tensor.covariantDerivative_inChart hg.toSmoothMetric chart hx
    isOpen_univ (mem_univ x) hs Fin.elim0 ![i,j,l]
  rw [Tensor.inChart_apply Initial.basis chart hx] at he
  have hb (a : Spatial) : Initial.basis a = RicciCoordinates.axis a :=
    RicciCoordinates.basis_apply a
  have hd (a : Spatial) (v : X) : Initial.basis.dualBasis a v = v a := by
    rw [Module.Basis.dualBasis_apply]
    exact RicciCoordinates.basis_repr v a
  have hc := RicciCoordinates.Γ_chart h.metric₂ h.smooth_metric (mem_univ x)
  refine he.trans ?_
  rw [Tensor.covarAt_apply, coefficients_eq]
  simp only [show (χ) x = x from rfl, show Fin.tail ![i,j,l] = ![j,l] from rfl,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, hb, hd,
    transpose, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.update_self, Function.update_of_ne (by decide : (0:Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1:Fin 2) ≠ 0), ← hc]
  rw [Einstein.ConstraintFields.covariant, RicciCoordinates.part]
  ring

theorem div (hg : IsRiemannian I (Final.metricField g)) (hk : ContDiff ℝ ∞ k)
    (h : Einstein.ConstraintFields.Patch univ (matrixField g) (matrixField k))
    (x : X) (j : Spatial) :
    Initial.divergence hg (Final.metricField k) x (basis x j) =
      divergence Radial.partial₁ (matrixField g) (matrixField k) x j := by
  rw [Initial.divergence_components _ _ (basis x),inverse,Finset.sum_comm]
  simp only [divergence, WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have hi : (matrixField g x)⁻¹ l i = (matrixField g x)⁻¹ i l :=
    (Matrix.isHermitian_iff_isSymm.mp (h.positive _ (mem_univ x)).isHermitian).inv.apply i l
  rw [hi,covariant hg hk h]
  simp only [Einstein.ConstraintFields.covariant, Finset.sum_add_distrib, gamma
    (contDiffOn_univ.mp h.smooth_metric), sub_sub]
  rfl

end Curvature.Extension.Classical.Cartesian
