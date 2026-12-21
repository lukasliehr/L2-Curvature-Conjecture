import Curvature.Geometry.NormalEvolution.First
import Curvature.Geometry.CurvatureTensor

/-!
# Evolution of the second fundamental form

For `st:fd010-1:normal-second-form`, identify the spatial connection by
metric compatibility and torsion. This computes the Hessian term using
a spatial derivative of the normal speed pairing. The curvature term
then follows by commuting the two parameter directions along the map.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.NormalEvolution.Data

open AlongMap

variable {d : ℕ} {O : Set (Param d)} {x : Param d}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {X : Param d → M} {T : Field E X} {n : Param d → ℝ}
    (h : Data g O X T n) (hg : SmoothMetric 𝓘(ℝ,E) g)

include h hg

theorem metric_space (hx : x ∈ O) (i j k : Fin d) :
    part (space i) (fun y => metric g X y j k) x =
      g (X x) (D hg (space i) (tangent E X j) x) (tangent E X k x) +
      g (X x) (tangent E X j x) (D hg (space i) (tangent E X k) x) :=
  (metric_pairing hg h.isOpen h.joint
    (velocity_regular h.isOpen h.joint (h.mixed_space i j))
    (velocity_regular h.isOpen h.joint (h.mixed_space i k)) hx).lineDeriv

theorem connection_eq (hx : x ∈ O) (k i j : Fin d) :
    connection (metric g X) x k i j =
      ∑ a, (metric g X x)⁻¹ k a *
        g (X x) (D hg (space i) (tangent E X j) x) (tangent E X a x) := by
  have ht (a b : Fin d) : D hg (space a) (tangent E X b) x =
      D hg (space b) (tangent E X a) x :=
    torsion hg h.isOpen h.joint (h.mixed_space a b) hx
  rw [connection,RicciCoordinates.G,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [RicciCoordinates.L,Matrix.of_apply,h.metric_space hg hx]
  rw [ht j i,ht a i,ht a j,hg.symm _ (tangent E X j x),
    hg.symm _ (tangent E X i x)]
  ring

theorem hessian_pair (hx : x ∈ O) (i j : Fin d) :
    g (X x) (D hg (space i) (D hg (time d) T) x) (tangent E X j x) =
      hessian (metric g X) n x i j := by
  have hd := metric_pairing hg h.isOpen h.joint
    (D_regular hg h.isOpen h.joint (h.mixed_time i) (h.mixed_normal i))
    (velocity_regular h.isOpen h.joint (h.mixed_space i j)) hx
  have he : part (space j) n =ᶠ[𝓝 x]
      fun y => g (X y) (D hg (time d) T y) (tangent E X j y) :=
    (h.isOpen.eventually_mem hx).mono fun y hy => (h.normal_speed_pair hg hy j).symm
  have hp : part (space i) (part (space j) n) x =
      g (X x) (D hg (space i) (D hg (time d) T) x) (tangent E X j x) +
      g (X x) (D hg (time d) T x) (D hg (space i) (tangent E X j) x) :=
    (hd.congr_of_eventuallyEq he).lineDeriv
  rw [hessian, Matrix.of_apply, hp, eq_sub_iff_add_eq, add_right_inj]
  rw [h.normal_time hg hx]
  simp only [h.connection_eq hg hx, Finset.sum_mul, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hg.symm _ (tangent E X b x)]
  ring

theorem square_pair (hx : x ∈ O) (i j : Fin d) :
    g (X x) (D hg (space i) T x) (D hg (space j) T x) =
      (second hg T x * (metric g X x)⁻¹ * second hg T x) i j := by
  have hp (b : Fin d) : g (X x) (tangent E X b x) (D hg (space j) T x) =
      -second hg T x b j := by
    rw [hg.symm, (h.second_symm hg hx).apply j b, second, Matrix.of_apply, neg_neg]
  rw [h.normal_space hg hx i]
  simp only [map_neg,neg_apply,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hp,
    Matrix.mul_apply,Finset.sum_mul,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem curvature_pair (hx : x ∈ O) (i j : Fin d) :
    g (X x) (D hg (time d) (D hg (space i) T) x) (tangent E X j x) =
      hessian (metric g X) n x i j - n x * electric hg T x i j := by
  have hc := curvature hg h.isOpen h.joint (h.mixed_time i).symm (h.mixed_normal i).symm hx
  rw [h.speed x hx,(hg.mixed_smul _ _ _ _).1] at hc
  rw [sub_eq_iff_eq_add.mp hc,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    h.hessian_pair hg hx,← hg.lower_mixed,hg.four_swap_last,mul_neg,add_comm]
  rfl

theorem second_time (hx : x ∈ O) (i j : Fin d) :
    HasLineDerivAt ℝ (fun y => second hg T y i j)
      (-hessian (metric g X) n x i j + n x * electric hg T x i j -
        n x * (second hg T x * (metric g X x)⁻¹ * second hg T x) i j) x (time d) := by
  have hd := metric_pairing hg h.isOpen h.joint
    (D_regular hg h.isOpen h.joint (h.mixed_time i).symm (h.mixed_normal i).symm)
    (velocity_regular h.isOpen h.joint (h.mixed_time j)) hx
  have he : -hessian (metric g X) n x i j + n x * electric hg T x i j -
        n x * (second hg T x * (metric g X x)⁻¹ * second hg T x) i j =
      -(g (X x) (D hg (time d) (D hg (space i) T) x) (tangent E X j x) +
      g (X x) (D hg (space i) T x) (D hg (time d) (tangent E X j) x)) := by
    rw [h.curvature_pair hg hx, h.tangent_time hg hx, map_add, map_smul, map_smul,
      h.normal_orthogonal hg hx, h.square_pair hg hx, smul_eq_mul, smul_eq_mul]
    ring
  rw [he]
  exact HasDerivAt.neg hd

end Curvature.NormalEvolution.Data
