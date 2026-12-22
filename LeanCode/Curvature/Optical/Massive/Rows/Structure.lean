import Curvature.Optical.Massive.Blocks.Skew

/-!
# The Clifford identities and the extra covector slot

Lemma `st:fd110-1:rows`. Parallelism in an orthonormal frame is the
intertwining of the two rotation operators. Tensoring with an extra
covector retains the identities, including the contribution from
rotation of that new slot.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Block

open Sharp (X)
open Sobolev (Gradient axis)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]

structure Clifford (D : Block W) : Prop where
  metric : D.Metric
  parallel : ∀ g, D.S (D.A g) = D.A (D.extra.S g)
  skew : ∀ ξ u v, ⟪D.symbol ξ u,v⟫_ℂ = -⟪u,D.symbol ξ v⟫_ℂ
  square : ∀ ξ u, D.symbol ξ (D.symbol ξ u) = -(‖ξ‖^2) • u

namespace Clifford

variable {D : Block W} (h : D.Clifford)
include h

theorem extra : D.extra.Clifford := by
  refine ⟨h.metric.extra,fun g => ?_,fun ξ u v => ?_,fun ξ u => ?_⟩
  · apply PiLp.ext
    intro j
    let col : Fin 2 → Gradient 2 W := fun b => WithLp.toLp 2 fun i => g i b
    have hc : (WithLp.toLp 2 (fun i => (D.extra.extra.S g) i j) : Gradient 2 W) =
        D.extra.S (col j) - ∑ b, turn b j • col b := by
      apply PiLp.ext
      intro i
      change (D.extra.extra.S g) i j = _
      simp only [extra_S,Fin.sum_univ_two,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
        col]
      abel
    rw [extra_S,extra_A,extra_A,hc,map_sub,map_sum,h.parallel]
    congr 1
    exact Finset.sum_congr rfl fun b _ => (D.A.map_smul_of_tower (turn b j) (col b)).symm
  · rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h.skew ξ (u j) (v j)
  · apply PiLp.ext
    intro j
    exact h.square ξ (u j)

theorem adjoint [CompleteSpace W] (ξ : X) : (D.symbol ξ).adjoint = -D.symbol ξ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,neg_apply,inner_neg_left,
    h.skew,neg_neg]

theorem square_map (ξ : X) :
    (D.symbol ξ).comp (D.symbol ξ) = -(‖ξ‖^2) • ContinuousLinearMap.id ℂ W :=
  ContinuousLinearMap.ext (h.square ξ)

theorem covariant (L : Coordinates) {u : X → Gradient 2 W} {x : X}
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    D.grad L (fun y => D.A (u y)) x i = D.A (D.extra.grad L u x i) := by
  let T := D.A.restrictScalars ℝ
  rw [grad_apply,grad_apply,h.parallel,map_add,D.A.map_smul_of_tower]
  change fderiv ℝ (T ∘ u) x (L.e x i) + _ = _
  rw [fderiv_comp _ T.differentiableAt hu,T.fderiv,ContinuousLinearMap.comp_apply]
  rfl

end Clifford
end Curvature.Optical.Massive.Block
