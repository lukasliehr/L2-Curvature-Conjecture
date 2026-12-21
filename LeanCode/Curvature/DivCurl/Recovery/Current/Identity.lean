import Curvature.DivCurl.Recovery.Current.Field
import Curvature.Tensor.Commutation

/-!
# Exact current identity with all covariant slots

For Step 3 of `st:a21-intrinsic-recovery:bounds`, expand both products
of first derivatives and use the exact tensor commutator on the
difference of second derivatives. This is the parallel case of
`st:ordinary:current` for the chosen input and arbitrary output rank.
-/

open Module Set
open scoped ContDiff Manifold

noncomputable section

namespace Curvature.DivCurl.Recovery.Current

open Tensor

private theorem principal {A : Type*} [Fintype A] (z : Spatial → Spatial → A → ℝ) :
    (∑ i, ∑ j, ∑ a, (z i j a * z j i a - z i i a * z j j a)) =
      (∑ i, ∑ j, ∑ a, z i j a ^ 2) -
      (1/2) * (∑ i, ∑ j, ∑ a, (z i j a - z j i a)^2) -
      ∑ a, (∑ i, z i i a)^2 := by
  have ht : (∑ i, ∑ j, ∑ a, z i i a * z j j a) = ∑ a, (∑ i, z i i a)^2 := by
    simp only [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a i => ∑ j, z i i a * z j j a)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have he : (∑ i, ∑ j, ∑ a, z j i a ^ 2) = ∑ i, ∑ j, ∑ a, z i j a ^ 2 :=
    Finset.sum_comm
  have hsq (x y : ℝ) : (x-y)^2 = x^2 + y^2 - 2 * (x*y) := by ring
  simp only [hsq,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ht,he]
  ring

private theorem interchange {A : Type*} [Fintype A] (f : Spatial → A → ℝ)
    (w : Spatial → Spatial → Spatial → A → ℝ) :
    (∑ i, ∑ j, ∑ a, (f j a * w i j i a - f i a * w i j j a)) =
      ∑ i, ∑ j, ∑ a, f j a * (w i j i a - w j i i a) := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact congrArg (_ - ·) Finset.sum_comm

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] [DecidableEq ι]
    {g : BilinearField 𝓘(ℝ, E) M} {p : M} {n : ℕ}
    (hg : IsRiemannian 𝓘(ℝ, E) g) {b : Basis ι ℝ E} (s : Fin (n+1))
    {F : Field E M 0 (n+1)}

local notation "dF" => covariantDerivative b hg.toSmoothMetric F

theorem derivative_sq (e : Frame hg p) (Z : Field E M 0 (n+2)) :
    hg.tensorNorm (Z p) ^ 2 = ∑ i, ∑ j, ∑ I, P s e.val (Z p) i j I ^ 2 := by
  rw [tensorNorm_components hg e Z, arrayNorm_sq, Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0, sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Fin.insertNthEquiv (fun _ => Spatial) s).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Curvature acts negatively on each covariant slot, including `s`. -/
def action (e : Frame hg p) (F : Field E M 0 (n+1)) (i j k : Spatial)
    (I : Fin n → Spatial) : ℝ :=
  let J := s.insertNth (α := fun _ => Spatial) k I
  Neg.neg (∑ l, ∑ u, curvature hg e i j u (J l) *
    components e.val 0 _ (F p) (Fin.elim0, Function.update J l u))

def error (e : Frame hg p) (F : Field E M 0 (n+1)) : ℝ :=
  ∑ i, ∑ j, ∑ I, entry s e.val (F p) j I * action hg s e F i j i I

theorem commute (hF : RegularOn b ∞ F univ) (e : Frame hg p)
    (i j k : Spatial) (I : Fin n → Spatial) :
    let w := Q s e.val (covariantDerivative b hg.toSmoothMetric dF p)
    w i j k I - w j i k I = action hg s e F i j k I := by
  let J := s.insertNth (α := fun _ => Spatial) k I
  have h := covariant_commutation_lower hg.toSmoothMetric isOpen_univ (mem_univ p)
    hF e.val (e.val i) (e.val j) J
  simp only [insert_basis] at h
  simp only [Q,P,insert_basis]
  refine h.trans ?_
  unfold action
  dsimp only
  refine congrArg Neg.neg (Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun u _ => congrArg (· * _) ?_)
  rw [Basis.dualBasis_apply,curvature_apply]
  exact (e.property.coord _ _).symm

theorem divergence_identity (hF : RegularOn b ∞ F univ) (e : Frame hg p) :
    hg.divergence (vector hg b s F) p =
      hg.tensorNorm (dF p) ^ 2 -
      (1/2) * (∑ i, ∑ j, ∑ I, H s e.val (dF p) i j I ^ 2) -
      (∑ I, D s e.val (dF p) I ^ 2) + error hg s e F := by
  rw [divergence_expansion hg s hF e]
  rw [Finset.sum_add_distrib, principal, interchange, derivative_sq hg s e dF]
  simp only [H,D,error,commute hg s hF e]

end Curvature.DivCurl.Recovery.Current
