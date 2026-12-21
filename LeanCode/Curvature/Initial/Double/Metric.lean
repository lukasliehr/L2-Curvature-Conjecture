import Curvature.Geometry.Bochner.Derivative
import Curvature.Initial.Continuity.Geometry
import Curvature.Initial.ForcedStrip.Norms.Tensor
import Curvature.Parabolic.GraphSetting.Metric

/-!
# The Cartesian metric of the two foliations

Definition 62.1, `st:initial-dd:setting`. The metric is only C²
on the given open set. Raising a covector is pointwise algebra.
The compatibility calculation uses one derivative of the given
symmetric field and the Koszul expression at that point.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat axis)

structure Metric where
  Ω : Set Ambient
  g : Field
  open_set : IsOpen Ω
  regular : ContDiffOn ℝ 2 g Ω
  positive : ∀ x ∈ Ω, (g x).PosDef

namespace Metric
variable (M : Metric)

abbrev dot := field M.g
def length (x v : Ambient) := Continuity.length (M.g x) v
def J (x : Ambient) := Real.sqrt (M.g x).det
def volumeG := (Continuity.dV M.g).restrict M.Ω

def tensorLength {r t : ℕ} (x : Ambient) (T : ForcedStrip.AmbientTensor r t) :=
  ForcedStrip.Norms.length (M.g x) T

def raise (x : Ambient) (T : Chart.Form Ambient) := (M.dot x).inverse.comp T
def trace (x : Ambient) (T : Chart.Form Ambient) := Chart.traceL (M.raise x T)
def grad (f : Ambient → ℝ) := Chart.scalarGradient M.dot f
def hess (f : Ambient → ℝ) := Chart.scalarHessian M.dot f
def Γ := Chart.christoffel M.dot
def nabla (V : Ambient → Ambient) (x : Ambient) : Ambient →L[ℝ] Ambient :=
  fderiv ℝ V x + (M.Γ x).flip (V x)
def div (V : Ambient → Ambient) (x : Ambient) := ∑ j : Fin 3, M.nabla V x (axis j) j

theorem nabla_apply (V : Ambient → Ambient) (x v : Ambient) :
    M.nabla V x v = fderiv ℝ V x v + M.Γ x v (V x) := rfl

theorem div_trace (V : Ambient → Ambient) (x : Ambient) :
    M.div V x = Chart.traceL (M.nabla V x) := by
  rw [Chart.traceL_eq_sum _ (RicciCoordinates.basis 3)]
  simp only [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply,div]

theorem metric₂ : RicciCoordinates.Metric₂ M.g M.Ω :=
  ⟨M.open_set,M.regular,fun _ hx => Matrix.isHermitian_iff_isSymm.mp (M.positive _ hx).isHermitian,
    fun _ hx => (M.positive _ hx).det_pos.ne'⟩

theorem dot_regular : ContDiffOn ℝ 2 M.dot M.Ω :=
  RicciCoordinates.field_regular M.regular

theorem inverse_regular : ContDiffOn ℝ 2 (fun x => (M.dot x).inverse) M.Ω := by
  apply M.open_set.contDiffOn_iff.mpr
  intro x hx
  exact (RicciCoordinates.form_invertible (M.metric₂.inv x hx)).contDiffAt_map_inverse.comp x
    (M.dot_regular.contDiffAt (M.open_set.mem_nhds hx))

variable {x : Ambient} (hx : x ∈ M.Ω)
include hx

theorem symmetric (v w : Ambient) : M.dot x v w = M.dot x w v :=
  RicciCoordinates.form_symm (M.metric₂.symm x hx) _ _

theorem pos {v : Ambient} (hv : v ≠ 0) : 0 < M.dot x v v :=
  Parabolic.Graph.form_positive (M.positive x hx) hv

theorem J_pos : 0 < M.J x := Real.sqrt_pos.mpr (M.positive _ hx).det_pos

theorem invertible : (M.dot x).IsInvertible := RicciCoordinates.form_invertible (M.metric₂.inv x hx)

theorem dot_diff : DifferentiableAt ℝ M.dot x :=
  (M.dot_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)

theorem musical (T : Chart.Form Ambient) (v w : Ambient) :
    M.dot x (M.raise x T v) w = T v w := by
  rw [raise,ContinuousLinearMap.comp_apply,(M.invertible hx).self_apply_inverse]

theorem gradient_pair (f : Ambient → ℝ) (v : Ambient) :
    M.dot x (M.grad f x) v = fderiv ℝ f x v := by
  rw [grad,Chart.scalarGradient,(M.invertible hx).self_apply_inverse]

/-- Freeze the bilinear form at x for the purely algebraic Gram formula. -/
theorem inverse_entries (v : Ambient) (i : Fin 3) :
    v i = ∑ j, (M.g x)⁻¹ i j * M.dot x v (axis j) := by
  have hh : Chart.IsMetricOn (fun _ => M.dot x) univ :=
    ⟨isOpen_univ,contDiffOn_const,fun _ _ => M.symmetric hx,fun _ _ => M.invertible hx⟩
  have he := hh.coord_inverse_gram (mem_univ x) (RicciCoordinates.basis 3) v i
  simpa only [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply,
    dot,field,RicciCoordinates.gram_form] using he

theorem gradient_components (f : Ambient → ℝ) (i : Fin 3) :
    M.grad f x i = ∑ j, (M.g x)⁻¹ i j * fderiv ℝ f x (axis j) := by
  rw [M.inverse_entries hx (M.grad f x)]
  simp only [M.gradient_pair hx]

theorem derivative_symm (u v w : Ambient) :
    fderiv ℝ M.dot x u v w = fderiv ℝ M.dot x u w v := by
  let L := (ContinuousLinearMap.flipₗᵢ ℝ Ambient Ambient ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have he : M.dot =ᶠ[𝓝 x] (L ∘ M.dot) := by
    filter_upwards [M.open_set.mem_nhds hx] with y hy
    exact ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => M.symmetric hy a b
  have he' : fderiv ℝ M.dot x = L.comp (fderiv ℝ M.dot x) :=
    (he.fderiv_eq (𝕜 := ℝ)).trans (L.hasFDerivAt.comp x (M.dot_diff hx).hasFDerivAt).fderiv
  exact congrArg (fun D : Ambient →L[ℝ] Chart.Form Ambient => D u v w) he'

theorem lower (u v w : Ambient) :
    M.dot x (M.Γ x u v) w = 1/2 * (fderiv ℝ M.dot x u v w + fderiv ℝ M.dot x v u w -
      fderiv ℝ M.dot x w u v) := by
  rw [Γ,Chart.christoffel_apply,(M.invertible hx).self_apply_inverse,Chart.koszul_apply]

theorem components (i j k : Fin 3) :
    M.Γ x (axis i) (axis j) k = 1/2 * ∑ m, (M.g x)⁻¹ k m *
      (RicciCoordinates.grad M.g x i j m + RicciCoordinates.grad M.g x j i m -
        RicciCoordinates.grad M.g x m i j) := by
  rw [M.inverse_entries hx,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [M.lower hx]
  simp only [dot,RicciCoordinates.field_derivative (M.metric₂.diff hx) (M.dot_diff hx)]
  ring

theorem torsion (u v : Ambient) : M.Γ x u v = M.Γ x v u := by
  apply (M.invertible hx).injective
  apply ContinuousLinearMap.ext
  intro w
  rw [M.lower hx,M.lower hx,M.derivative_symm hx w u v,add_comm]

theorem compatible (u v w : Ambient) :
    fderiv ℝ M.dot x u v w = M.dot x (M.Γ x u v) w + M.dot x v (M.Γ x u w) := by
  rw [M.symmetric hx v,M.lower hx,M.lower hx,M.derivative_symm hx u w v]
  ring

theorem vector_compatible {V W : Ambient → Ambient} (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) (u : Ambient) :
    fderiv ℝ (fun y => M.dot y (V y) (W y)) x u =
      M.dot x (M.nabla V x u) (W x) + M.dot x (V x) (M.nabla W x u) := by
  have hd := ((M.dot_diff hx).hasFDerivAt.clm_apply hV.hasFDerivAt).clm_apply hW.hasFDerivAt
  rw [hd.fderiv]
  simp only [nabla_apply,map_add,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    M.compatible hx]
  ring

end Metric
end Curvature.Initial.Double
