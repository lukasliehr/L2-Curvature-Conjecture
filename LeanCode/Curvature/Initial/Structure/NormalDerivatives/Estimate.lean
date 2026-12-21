import Curvature.Initial.Structure.NormalDerivatives.Length
import Curvature.Initial.Structure.NormalDerivatives.Alpha
import Curvature.Initial.Structure.NormalDerivatives.Second

/-!
# Pointwise second derivative of the unit normal

Lemma 53.16 (`st:x3-067:normal-derivatives`). Lower the vector
slot with the ambient metric. Its covariant derivative is the
lowered second derivative by metric compatibility. Bound the
difference from the derivative of the second form before taking
the length. The only parameter in the constant is the prescribed
positive lower bound for the lapse.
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

def cost (c : ℝ) := c⁻¹ + 9 * (c⁻¹)^2 + A c

theorem cost_pos {c : ℝ} (hc : 0 < c) : 0 < cost c := by
  have ha := A_pos hc
  unfold cost
  positivity

def lowerNormal : BilinearField I M := fun q =>
  (g q).comp (D.metric.vectorDerivative N q)

def secondDerivative (B : BilinearField I M) :=
  Tensor.covariantDerivative b₀ D.metric.toSmoothMetric (Tensor.ofFormField B)

include he in
theorem error_bound (hp : p ∈ U) {c : ℝ} (hc : 0 < c) (ha : c ≤ a p)
    (i j l : Fin 3) :
    |Tensor.evaluate Fin.elim0 ![fr i,fr j,fr l] (secondDerivative D (lowerNormal D) p) -
      Tensor.evaluate Fin.elim0 ![fr i,fr j,fr l] (secondDerivative D D.theta p)| ≤
        cost c * (hess D p fr + second D p fr ^ 2 + da g u p ^ 2) := by
  unfold secondDerivative lowerNormal
  rw [D.derivative_pair_second hp]
  rw [show ∀ x y z : ℝ, x + y + z - x = y+z by intros; ring, cost,add_mul (c⁻¹ + _)]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have hn : |g p (D.metric.vectorDerivative N p (fr i)) (fr j)| ≤ firstN D p fr :=
      entry (fun z : R2 => g p (D.metric.vectorDerivative N p (fr z.1)) (fr z.2)) (i,j)
    exact (mul_le_mul (hn.trans (firstN_le D he hp hc ha)) (alpha_le D he hp hc ha l)
      (abs_nonneg _) ((abs_nonneg _).trans (hn.trans (firstN_le D he hp hc ha)))).trans
        (product (inv_nonneg.mpr hc.le) (nonneg _))
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (n_le D he hp j)).trans
      (alpha_bound D he hp hc ha i l)

theorem second_bound (hp : p ∈ U) {c : ℝ} (hc : 0 < c) (ha : c ≤ a p) :
    D.metric.tensorNorm (secondDerivative D (lowerNormal D) p) ≤
    D.metric.tensorNorm (secondDerivative D D.theta p) + (27 * cost c) *
      (D.metric.tensorNorm (Tensor.ofFormField (fun x => (g x).comp
        ((D.metric.vectorDerivative (gradient I g a) x).comp (proj g u x))) p) +
        D.metric.tensorNorm (Tensor.ofFormField D.theta p)^2 + da g u p ^ 2) := by
  have hf := D.metric.exists_ortho p
  rw [D.dim] at hf
  obtain ⟨e,he⟩ := hf
  obtain ⟨h₁,_,_,h₄⟩ := lengths D he hp
  rw [h₁,h₄,mul_assoc]
  exact three_compare D he (secondDerivative D (lowerNormal D) p)
    (secondDerivative D D.theta p) (error_bound D he hp hc ha)

end Curvature.Initial.LocalLevels.Data.NormalDerivatives
