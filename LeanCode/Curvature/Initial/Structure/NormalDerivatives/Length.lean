import Curvature.Initial.Structure.NormalDerivatives

/-!
# Comparing rank-three lengths in a single frame

For Lemma 53.16 (`st:x3-067:normal-derivatives`) use the sum
of the squared entries over all three slots. Comparing the
difference preserves coefficient one on the derivative of θ.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data.NormalDerivatives

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {fr : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,V) p)}
    (he : Observer.OrthoFrame (ι := Fin 3) (g p).toBilinForm fr)

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u
local notation "a" => lapse g u
local notation "b₀" => finBasis ℝ V
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def columns (fr : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (T : Tensor (TangentSpace I p) 0 3) (i : R3) :=
  Tensor.evaluate Fin.elim0 ![fr i.1,fr i.2.1,fr i.2.2] T

include he in
theorem length_three (T : Tensor (TangentSpace I p) 0 3) :
    D.metric.tensorNorm T = length (columns fr T) := by
  letI := tangent_finite I p
  have hh : ∀ i j, D.metric.flat p (fr i) (fr j) = if i = j then 1 else 0 := he
  rw [IsRiemannian.tensorNorm,DivCurl.tensorNorm_three hh,DivCurl.threeNorm]
  symm
  rw [← Real.sqrt_sq (nonneg _),square,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have hw : fr ∘ ![i,j,l] = ![fr i,fr j,fr l] := by funext b; fin_cases b <;> rfl
  rw [DivCurl.tensorThree,Tensor.components_eq_evaluate,hw,
    Subsingleton.elim (fr.dualBasis ∘ Fin.elim0) Fin.elim0]
  rfl

include he in
theorem three_compare (T S : Tensor (TangentSpace I p) 0 3) {C : ℝ}
    (h : ∀ i j l, |Tensor.evaluate Fin.elim0 ![fr i,fr j,fr l] T -
      Tensor.evaluate Fin.elim0 ![fr i,fr j,fr l] S| ≤ C) :
    D.metric.tensorNorm T ≤ D.metric.tensorNorm S + 27 * C := by
  rw [length_three D he,length_three D he]
  refine (compare (columns fr T) (columns fr S) (c := C) fun i => h i.1 i.2.1 i.2.2).trans_eq ?_
  norm_num [R3]

theorem product {b t d h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    (t + 9*b*d) * (b*d) ≤ (b + 9*b^2)*(h+t^2+d^2) := by
  nlinarith only [mul_nonneg hb (sq_nonneg (t-d)),mul_nonneg hb (sq_nonneg t),
    mul_nonneg hb (sq_nonneg d),mul_nonneg hb hh,
    mul_nonneg (sq_nonneg b) hh,mul_nonneg (sq_nonneg b) (sq_nonneg t)]

end Curvature.Initial.LocalLevels.Data.NormalDerivatives
