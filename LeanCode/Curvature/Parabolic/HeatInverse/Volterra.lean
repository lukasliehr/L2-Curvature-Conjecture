import Curvature.Parabolic.HeatInverse.Model
import Curvature.Parabolic.HeatInverse.Volterra.Equation

/-!
# Energy solution for frequency-truncated data

For `sc:parabolic:heat-inverse`, solve the bounded evolution in the
ambient space. Both terms in the velocity are fixed by the projection.
Projection therefore fixes its primitive at every time. The band lift
gives the two higher-order fields of the energy triple.
-/

open Set Filter MeasureTheory
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Parabolic.HeatInverse.Model

open Energy (μ Times Square start primitive pathClass)
open CurveIntegral (extend)

variable {T : ℝ} {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]
    {i : Y →L[𝕜] X} {j : Z →L[𝕜] Y} {A : Z →L[𝕜] X} (M : Model i j A)

private theorem projected_velocity (n : ℕ) (f u : Square T X) :
    ∀ᵐ r ∂μ T, M.P n (((M.P n).compLpL 2 _ f -
      A.compLpL 2 _ ((M.L n).compLpL 2 _ u)) r) =
        ((M.P n).compLpL 2 _ f - A.compLpL 2 _ ((M.L n).compLpL 2 _ u)) r := by
  filter_upwards [Lp.coeFn_sub ((M.P n).compLpL 2 _ f) (A.compLpL 2 _ ((M.L n).compLpL 2 _ u)),
    (M.P n).coeFn_compLpL f,A.coeFn_compLpL ((M.L n).compLpL 2 _ u),
    (M.L n).coeFn_compLpL u] with r hr hp ha hl
  rw [hr,Pi.sub_apply,hp,ha,hl,map_sub,M.idempotent]
  exact congrArg (M.P n (f r) - ·) (M.project_B n (u r))

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

theorem band (hT : 0 < T) (n : ℕ) (f : Square T X) :
    ∃ w : Energy.zero hT i j, Energy.velocity w.val + A.compLpL 2 _ (Energy.lift w.val) =
      (M.P n).compLpL 2 _ f := by
  let g : Square T X := (M.P n).compLpL 2 _ f
  let B := (M.B n).restrictScalars ℝ
  obtain ⟨u,hu,_⟩ := Volterra.solve hT B g
  let U := pathClass hT u
  let W : Square T Z := (M.L n).compLpL 2 _ U
  let v : Square T X := g - A.compLpL 2 _ W
  have hw : ⇑W =ᵐ[μ T] fun r => M.L n (extend hT.le u r) := by
    refine ((M.L n).coeFn_compLpL U).trans ?_
    exact (Energy.pathClass_ae hT u).mono fun _ he => congrArg (M.L n) he
  have ha : ⇑(A.compLpL 2 _ W) =ᵐ[μ T] fun r => B (extend hT.le u r) :=
    (A.coeFn_compLpL W).trans (hw.mono fun _ hr => congrArg A hr)
  have hv (t : Times T) : u t = primitive v t := by
    rw [hu t,show v = g - A.compLpL 2 _ W from rfl,Energy.primitive_sub]
    exact congrArg (primitive g t - ·)
      (integral_congr_ae (ha.symm.filter_mono (ae_mono (Energy.measure_le t))))
  have hpu (t : Times T) : M.P n (u t) = u t := by
    rw [hv]
    exact Energy.primitive_fixed ((M.P n).restrictScalars ℝ) v (M.projected_velocity n f U) t
  let p : C(Times T,Y) :=
    ⟨fun t => j (M.L n (u t)),j.continuous.comp ((M.L n).continuous.comp u.continuous)⟩
  have h₀ : p (start hT) = 0 := by
    change j (M.L n (u (start hT))) = 0
    rw [hv,Energy.primitive_start,map_zero,map_zero]
  let w : Energy.Triple T X Y Z := WithLp.toLp 1 (p,WithLp.toLp 1 (W,v))
  have he : w ∈ Energy.space hT i j := by
    constructor
    · change ∀ᵐ r ∂μ T, ∀ hr : r ∈ Icc 0 T, j (W r) = p ⟨r,hr⟩
      filter_upwards [hw] with r hr hs
      rw [hr,show extend hT.le u r = u ⟨r,hs⟩ from CurveIntegral.extend_coe _ _ ⟨r,hs⟩]
      rfl
    intro t
    change i (p t) = i (p (start hT)) + primitive v t
    rw [h₀,map_zero,zero_add]
    exact (M.lift n (u t)).trans ((hpu t).trans (hv t))
  exact ⟨⟨⟨w,he⟩,h₀⟩,sub_add_cancel g (A.compLpL 2 _ W)⟩

end Curvature.Parabolic.HeatInverse.Model
