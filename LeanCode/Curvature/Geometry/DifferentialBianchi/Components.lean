import Curvature.Geometry.DifferentialBianchi.Ambient
import Curvature.Geometry.CurvatureTensor
import Curvature.Tensor.Derivative

/-!
# The mixed tensor components of the second Bianchi identity

For `sc:geometry:bianchi` the order of the four lower slots in the
derivative of the mixed tensor is the derivative vector, the input
of the endomorphism, and the two curvature directions.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.SmoothMetric

open Chart Atlas Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {χ : OpenPartialHomeomorph M E}
    [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
private theorem mixed_corrections (b : Basis ι ℝ E) (L : Lin E E)
    (R : Lin E (Lin E (Lin E E))) (P : Fin 1 → ι) (Q : Fin 3 → ι) :
    let T := fun (A : Fin 1 → ι) (B : Fin 3 → ι) =>
      b.dualBasis (A 0) (R (b (B 1)) (b (B 2)) (b (B 0)))
    let f := b.dualBasis (P 0)
    let u := b (Q 0)
    let v := b (Q 1)
    let w := b (Q 2)
    (∑ i, ∑ k, b.dualBasis (P i) (L (b k)) * T (Function.update P i k) Q) -
      (∑ j, ∑ k, b.dualBasis k (L (b (Q j))) * T P (Function.update Q j k)) =
    f (L (R v w u)) - (f (R v w (L u)) + f (R (L v) w u) + f (R v (L w) u)) := by
  intro T f u v w
  have ha := congrArg (fun y => f (L y)) (b.sum_repr (R v w u))
  have hb := congrArg (fun y => f (R v w y)) (b.sum_repr (L u))
  have hc := congrArg (fun y => f (R y w u)) (b.sum_repr (L v))
  have hd := congrArg (fun y => f (R v y u)) (b.sum_repr (L w))
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] at ha hb hc hd
  rw [← ha,← hb,← hc,← hd,Fin.sum_univ_one,Fin.sum_univ_three]
  simp [T,f,u,v,w,mul_comm]

theorem covarAt_mixedTensor (hg : SmoothMetric I g) (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas I ∞ M) {x : E} (hx : x ∈ χ.target)
    (u : E) (P : Fin 1 → ι) (Q : Fin 3 → ι) :
    covarAt b g χ hg.mixedTensor x u P Q =
      b.dualBasis (P 0) (curvatureOpDerivative (coefficients χ g) x
        u (b (Q 1)) (b (Q 2)) (b (Q 0))) := by
  let G := coefficients χ g
  let L := christoffel G x u
  let R := curvatureOp (christoffel G)
  have he : inChart b χ hg.mixedTensor P Q =ᶠ[𝓝 x]
      fun y => b.dualBasis (P 0) (R y (b (Q 1)) (b (Q 2)) (b (Q 0))) :=
    (χ.open_target.eventually_mem hx).mono fun _ hy => hg.mixedTensor_inChart b hχ P Q hy
  letI := FiniteDimensional.complete ℝ E
  have hR : DifferentiableAt ℝ R x :=
    ((contDiffOn_curvatureOp χ.open_target (hg.chart_metric hχ).smooth_christoffel).contDiffAt
      (χ.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hd : fderiv ℝ (inChart b χ hg.mixedTensor P Q) x u =
      b.dualBasis (P 0) (fderiv ℝ R x u (b (Q 1)) (b (Q 2)) (b (Q 0))) := by
    rw [he.fderiv_eq]
    have h := hasFDerivAt_eval (hasFDerivAt_eval (hasFDerivAt_eval
      hR.hasFDerivAt (b (Q 1))) (b (Q 2))) (b (Q 0))
    exact DFunLike.congr_fun
      ((b.dualBasis (P 0)).toContinuousLinearMap.hasFDerivAt.comp x h).fderiv u
  rw [covarAt_apply,hd,add_sub_assoc]
  simp only [hg.mixedTensor_inChart b hχ _ _ hx]
  rw [mixed_corrections b L (R x)]
  simp only [curvatureOpDerivative,add_apply,sub_apply,ContinuousLinearMap.comp_apply,
    map_sub,map_add,L,R,G]
  abel

theorem derivative_mixed_inChart (hg : SmoothMetric I g) (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas I ∞ M) {x : E} (hx : x ∈ χ.target)
    (P : Fin 1 → ι) (Q : Fin 4 → ι) :
    inChart b χ (covariantDerivative b hg hg.mixedTensor) P Q x =
      b.dualBasis (P 0) (curvatureOpDerivative (coefficients χ g) x
        (b (Q 0)) (b (Q 2)) (b (Q 3)) (b (Q 1))) := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  rw [covariantDerivative_inChart hg hχ hp isOpen_univ (mem_univ _) (hg.smooth_mixedTensor b)]
  exact hg.covarAt_mixedTensor b hχ hx _ P (Fin.tail Q)

theorem second_bianchi_inChart (hg : SmoothMetric I g) (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas I ∞ M) {x : E} (hx : x ∈ χ.target) (a i j k l : ι) :
    let D := inChart b χ (covariantDerivative b hg hg.mixedTensor)
    D ![a] ![i,l,j,k] x + D ![a] ![j,l,k,i] x + D ![a] ![k,l,i,j] x = 0 := by
  letI := FiniteDimensional.complete ℝ E
  have h := DFunLike.congr_fun
    ((hg.chart_metric hχ).second_bianchi_endomorphism hx (b i) (b j) (b k)) (b l)
  have he := congrArg (b.dualBasis a) h
  simp only [add_apply,zero_apply,map_add,map_zero] at he
  dsimp only
  rw [hg.derivative_mixed_inChart b hχ hx, hg.derivative_mixed_inChart b hχ hx,
    hg.derivative_mixed_inChart b hχ hx]
  exact he

end Curvature.SmoothMetric
