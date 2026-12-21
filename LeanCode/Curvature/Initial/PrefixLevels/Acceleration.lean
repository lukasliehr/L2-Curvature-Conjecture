import Curvature.Initial.Structure.NormalDerivatives
import Curvature.Initial.Structure.Sources

/-!
# The projected differential and acceleration

Lemma 53.15 (`st:fe067-1:prefix-levels`).
The lower bound 3/4 is used only at the given point. The
projected differential loses no factor in the metric norm.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open NormalDerivatives

/-- At every regular point with the stated lower bound, raising the tangential
lapse differential gives the projected gradient, which controls acceleration. -/
theorem prefix_acceleration (hp : p ∈ U) (ha : 3 / 4 ≤ lapse g u p) :
    let v := mvfderiv I (lapse g u) p -
      q g u p • normalFlat (g := g) (u := u) p
    (D.metric.flat p).symm v.toLinearMap = dP g u (lapse g u) p ∧
    D.alpha p = -(lapse g u p)⁻¹ • (D.metric.flat p).symm v.toLinearMap ∧
    Real.sqrt (g p (D.alpha p) (D.alpha p)) ≤ (4 / 3) * da g u p := by
  intro v
  have hv : (D.metric.flat p).symm v.toLinearMap = dP g u (lapse g u) p := by
    apply (D.metric.flat p).injective
    rw [LinearEquiv.apply_symm_apply]
    ext w
    exact (D.vForm_apply p w).symm
  refine ⟨hv,by rw [hv,D.alpha_eq hp],?_⟩
  obtain ⟨fr,he⟩ := D.ambient_frame p
  have hi : (lapse g u p)⁻¹ ≤ 4 / 3 := by
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) ha).trans_eq (by norm_num)
  have hs : Real.sqrt (g p (dP g u (lapse g u) p) (dP g u (lapse g u) p)) ≤ da g u p :=
    Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,v_sq D he hp⟩
  rw [D.alpha_eq hp,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,neg_mul_neg,← sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr (D.lapse_pos hp).le)]
  exact mul_le_mul hi hs (Real.sqrt_nonneg _) (by norm_num)

end Curvature.Initial.LocalLevels.Data
