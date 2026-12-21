import Curvature.Harmonic.Buffered.Contractions
import Curvature.Introduction.Maximal
import Curvature.Tensor.Derivative
import Curvature.DivCurl.Notation.Components

/-!
# Coordinate derivative of a two-tensor

For `st:fd036-1:buffered-chart-bounds` write the intrinsic derivative
in the basis determined by the actual chart. The first index is the
derivative direction. Both connection corrections use a single
contraction.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Buffered

open RicciCoordinates (Mat Γ)
open Sobolev (axis Gradient)
open Extension.Ball.Density (D₁ D₂)
open DivCurl (arrayNorm arrayNorm_contract)

open Atlas (coefficients coordinateBasis)
local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => Initial.basis
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {ε r : ℝ}
    {hg : IsRiemannian I g} (hχ : χ ∈ maximalAtlas I ∞ M)
    (hk : Atlas.SmoothEntries b₀ k) {y : X}

def nabla (hg : IsRiemannian I g) (k : BilinearField I M) :=
  Tensor.covariantDerivative b₀ hg.toSmoothMetric (Tensor.ofFormField k)

def entries (χ : OpenPartialHomeomorph M X) (F : Tensor.Field X M 0 3) (y : X) :=
  array fun i j l => Tensor.inChart b₀ χ F Fin.elim0 ![i,j,l] y

include hχ hk

omit [IsManifold I ∞ M] in
theorem smooth_k : ContDiffOn ℝ ∞ (metricMatrix χ k) χ.target :=
  by
    let L : Chart.Form X →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap {
      toFun A := Matrix.of fun i j => A (axis i) (axis j)
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    exact L.contDiff.comp_contDiffOn ((Atlas.smooth_entries_iff b₀).mp (hk χ hχ))

theorem nabla_coord (hg : IsRiemannian I g) (hy : y ∈ χ.target) (i j l : Fin 3) :
    entries χ (nabla hg k) y i j l = D₁ (metricMatrix χ k) y i j l -
      ((∑ a, Γ (metricMatrix χ g) a i j y * metricMatrix χ k y a l) +
       ∑ a, Γ (metricMatrix χ g) a i l y * metricMatrix χ k y j a) := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  have hh := Tensor.covariantDerivative_inChart hg.toSmoothMetric hχ hp isOpen_univ
    (mem_univ _) ((Tensor.regularOn_ofFormField_iff b₀).mpr hk) Fin.elim0 ![i,j,l]
  have ht : Fin.tail ![i,j,l] = ![j,l] := by ext a; fin_cases a <;> rfl
  have he : Tensor.inChart b₀ χ (Tensor.ofFormField k) Fin.elim0 ![j,l] =ᶠ[𝓝 (χ p)]
      fun z => metricMatrix χ k z j l :=
    (χ.open_target.eventually_mem hy).mono fun z hz => by
      rw [Tensor.inChart_ofFormField b₀ hχ k Fin.elim0 ![j,l] hz]
      simp [metricMatrix,Initial.basis,axis]
  have hd : DifferentiableAt ℝ (metricMatrix χ k) (χ p) :=
    ((smooth_k hχ hk).contDiffAt (χ.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hb (a : Fin 3) : b₀ a = axis a := RicciCoordinates.basis_apply a
  have hc (a u v : Fin 3) :
      (b₀).repr (Chart.christoffel (coefficients χ g) (χ p) (axis u) (axis v)) a =
      Γ (metricMatrix χ g) a u v (χ p) := by
    rw [RicciCoordinates.Γ_chart (metricMatrix_two hg hχ) (smooth_metricMatrix hg hχ) hy,
      field_metricMatrix]
    exact RicciCoordinates.basis_repr _ _
  rw [ht,Tensor.covarAt_apply,he.fderiv_eq,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,
    add_zero,Fin.sum_univ_two] at hh
  simp only [Tensor.inChart_ofFormField b₀ hχ k _ _ hy, Function.update_self,
    Function.update_of_ne (by decide : (1:Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0:Fin 2) ≠ 1), Basis.dualBasis_apply,hc,hb] at hh
  refine hh.trans ?_
  have hpart := RicciCoordinates.part_coord hd i j l
  exact congrArg (fun z => z -
    ((∑ a, Γ (metricMatrix χ g) a i j (χ p) * metricMatrix χ k (χ p) a l) +
       ∑ a, Γ (metricMatrix χ g) a i l (χ p) * metricMatrix χ k (χ p) j a)) hpart

theorem ordinary_bound (hg : IsRiemannian I g) (hy : y ∈ χ.target)
    (hi : ‖euclideanOperator (metricMatrix χ g y)⁻¹‖ ≤ 2) :
    ‖D₁ (metricMatrix χ k) y‖ ≤ ‖entries χ (nabla hg k) y‖ +
      6 * ‖D₁ (metricMatrix χ g) y‖ * ‖metricMatrix χ k y‖ := by
  let A := symbols (metricMatrix χ g) y
  let K := metricMatrix χ k y
  have he : D₁ (metricMatrix χ k) y = entries χ (nabla hg k) y +
      (action A K + array (fun i j l => action A Kᵀ i l j)) := by
    apply PiLp.ext
    intro i
    ext j l
    change _ = entries χ (nabla hg k) y i j l + _
    rw [nabla_coord hχ hk hg hy]
    exact (sub_add_cancel _ _).symm
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((correction_bound A K).trans ?_))
  exact mul_le_mul_of_nonneg_right (by
    have hh : ‖A‖ ≤ 3 * ‖D₁ (metricMatrix χ g) y‖ := symbols_bound _ _ hi
    linarith) (norm_nonneg K)

end Curvature.Harmonic.Buffered
