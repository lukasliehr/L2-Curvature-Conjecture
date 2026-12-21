import Curvature.Parabolic.Interior.Calculus
import Curvature.Parabolic.Interior.Elliptic
import Curvature.Parabolic.Interior.Quantitative

/-!
# Evolution of the two squared array lengths

Uniform ellipticity supplies the negative spatial square. The
first length is subtracted from a positive constant, and the
second retains half its negative Hessian square to pay for
localization at the maximum.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Interior

open Graph (Plane)
open Sobolev (Gradient axis)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set Event} {x : Event} {P : Event → E}
    {A : Event → RicciCoordinates.Mat 2} {V : Event → Plane}
    {z : Event} {R K η σ : ℝ}

def sqLen (P : Event → E) (x : Event) := ‖P x‖^2

def q (K η : ℝ) (P : Event → E) (x : Event) := 2*K^2*η^2 - sqLen P x

theorem sq_smooth (hp : ContDiffOn ℝ ∞ P U) : ContDiffOn ℝ ∞ (sqLen P) U := hp.norm_sq ℝ

theorem q_smooth (K η : ℝ) (hp : ContDiffOn ℝ ∞ P U) : ContDiffOn ℝ ∞ (q K η P) U :=
  contDiffOn_const.sub (sq_smooth hp)

theorem sq_eq_inner (P : Event → E) : sqLen P = fun z => ⟪P z,P z⟫ :=
  funext fun _ => (real_inner_self_eq_norm_sq _).symm

theorem D_sq (hp : DifferentiableAt ℝ P x) (i : Fin 2) :
    D (sqLen P) x i = 2 * ⟪P x,D P x i⟫ := by
  rw [sq_eq_inner,D_pair hp hp,real_inner_comm (D P x i),two_mul]

theorem D_sq_le (hp : DifferentiableAt ℝ P x) (i : Fin 2) :
    |D (sqLen P) x i| ≤ 2 * ‖P x‖ * ‖D P x‖ := by
  rw [D_sq hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ i) (norm_nonneg _))) zero_le_two

theorem L_sq (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U) (hx : x ∈ U)
    (ha : Elliptic (A x)) (V : Event → Plane) :
    L A V (sqLen P) x ≤ 2 * ⟪P x,L A V P x⟫ - ‖D P x‖^2 := by
  rw [sq_eq_inner,L_pair A V ho hp hp hx,real_inner_comm (L A V P x),two_mul]
  apply sub_le_sub_left
  rw [Sobolev.gradient_norm_sq]
  let M := fderiv ℝ (fun y => P (x.1,y)) x.2
  have he (i j) : ⟪D P x j,D P x i⟫ = ⟪D P x i,D P x j⟫ := real_inner_comm _ _
  have hh : ∀ i j, A x i j * (⟪D P x i,D P x j⟫ + ⟪D P x j,D P x i⟫) =
      2 * (A x i j * ⟪D P x i,D P x j⟫) := by
    intro i j
    rw [he i j]
    ring
  simp only [hh,← Finset.mul_sum]
  exact ha.coercive M

theorem L_sq_le (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U) (hx : x ∈ U)
    (ha : Elliptic (A x)) (V : Event → Plane) :
    L A V (sqLen P) x ≤ 2 * ‖P x‖ * ‖L A V P x‖ - ‖D P x‖^2 :=
  (L_sq ho hp hx ha V).trans (sub_le_sub_right
    ((mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two).trans_eq
      (mul_assoc ..).symm) _)

namespace Test
variable (h : Test z R K η σ P A V) (hK : 1 ≤ K) (hx : x ∈ Q z R)
include h hK hx

theorem q_bounds : η^2 ≤ q K η P x ∧ q K η P x ≤ 2*K^2*η^2 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (h.value x hx) 2
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hK) (sq_nonneg η)
  unfold q sqLen
  constructor <;> nlinarith [sq_nonneg ‖P x‖]

omit hK in
theorem Lq : ‖D P x‖^2/2 - lowerCost K*η^2 ≤ L A V (q K η P) x := by
  obtain ⟨U,ho,hs,hp,_⟩ := h.smooth
  have he := L_sq_le ho hp (hs hx) (h.elliptic x hx) V
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left (h.value x hx) zero_le_two)
    (h.first x hx) (norm_nonneg _) (mul_nonneg zero_le_two ((norm_nonneg _).trans (h.value x hx)))
  unfold q
  rw [L_sub A V ho contDiffOn_const (sq_smooth hp) (hs hx),L_const]
  linarith only [he,hb,lower_estimate η ‖D P x‖ K]

theorem LY : L A V (sqLen (D P)) x ≤
    upperCost K * (η^2+‖D P x‖^2+σ*‖D P x‖^4) - ‖D (D P) x‖^2/2 := by
  obtain ⟨U,ho,hs,hp,_⟩ := h.smooth
  exact (L_sq_le ho (D_smooth ho hp) (hs hx) (h.elliptic x hx) V).trans
    ((sub_le_sub_right (mul_le_mul_of_nonneg_left (h.second x hx) (by positivity)) _).trans
      (upper_estimate hK h.flag _ _ _))

end Test
end Curvature.Parabolic.Interior
