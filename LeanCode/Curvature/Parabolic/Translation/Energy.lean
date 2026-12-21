import Curvature.Parabolic.EnergySpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Transporting all three energy fields

Intertwining maps act on the two almost-everywhere classes and
on the entire continuous path. The path identity follows by passing
the base-space operator through the Bochner integral.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Parabolic.Energy

variable {T : ℝ} {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [CompleteSpace X] (hT : 0 < T) (i : Y →L[𝕜] X) (j : Z →L[𝕜] Y)

variable (A : X →L[𝕜] X) (B : Y →L[𝕜] Y) (D : Z →L[𝕜] Z)
    (h₁ : ∀ y, i (B y) = A (i y)) (h₂ : ∀ z, j (D z) = B (j z))

include h₁ h₂ in
def transport (u : space hT i j) : space hT i j := by
  let p : C(Times T,Y) := ⟨B ∘ path u,B.continuous.comp (path u).continuous⟩
  let l := D.compLpL 2 (μ T) (lift u)
  let v := A.compLpL 2 (μ T) (velocity u)
  refine ⟨WithLp.toLp 1 (p,WithLp.toLp 1 (l,v)),?_,?_⟩
  · change ∀ᵐ r ∂μ T, ∀ hr : r ∈ Icc 0 T, j (l r) = p ⟨r,hr⟩
    filter_upwards [compatibility u,D.coeFn_compLpL (lift u)] with r hr he h
    change l r = D (lift u r) at he
    rw [he,h₂,hr h]
    rfl
  · intro t
    change i (B (path u t)) = i (B (path u (start hT))) + primitive v t
    have hu : i (path u t) = i (path u (start hT)) + primitive (velocity u) t := u.property.2 t
    rw [h₁,h₁,hu,map_add]
    apply congrArg (A (i (path u (start hT))) + ·)
    unfold primitive
    rw [← A.integral_comp_comm ((integrable (velocity u)).mono_measure (measure_le t))]
    exact integral_congr_ae (((A.coeFn_compLpL (velocity u)).filter_mono (ae_mono (measure_le t))).symm)

private theorem norm_square {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (L : E →L[𝕜] E) (hL : ∀ x, ‖L x‖ = ‖x‖) (f : Square T E) :
    ‖L.compLpL 2 (μ T) f‖ = ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [L.coeFn_compLpL f] with s hs
  rw [hs,hL]

theorem transport_norm (hA : ∀ x, ‖A x‖ = ‖x‖) (hB : ∀ y, ‖B y‖ = ‖y‖)
    (hD : ∀ z, ‖D z‖ = ‖z‖) (u : space hT i j) :
    ‖transport hT i j A B D h₁ h₂ u‖ = ‖u‖ := by
  have hp : ‖path (transport hT i j A B D h₁ h₂ u)‖ = ‖path u‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm,ContinuousMap.norm_eq_iSup_norm]
    exact iSup_congr fun t => hB (path u t)
  rw [norm_eq,norm_eq,hp]
  exact congrArg (‖path u‖ + ·) (congrArg₂ (· + ·)
    (norm_square D hD (lift u)) (norm_square A hA (velocity u)))

theorem transport_zero (u : space hT i j) (h : u ∈ zero hT i j) :
    transport hT i j A B D h₁ h₂ u ∈ zero hT i j := by
  change B (initial u) = 0
  rw [show initial u = 0 from h,map_zero]

end Curvature.Parabolic.Energy
