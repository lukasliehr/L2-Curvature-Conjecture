import Curvature.Green.LogLapse.Basic
import Curvature.Green.Weak.Basic
import Curvature.Measure.Divergence

/-!
# Moving both derivatives onto the compact test

For `st:global-maximal:lapse-W2`, both integrations by parts use the
same Borel volume. In the reverse direction it is the vector field
that has compact support.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X volumeMeasure laplacian)

local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {a b : M → ℝ}

omit [IsManifold I ∞ M] in
private theorem gradient_support : vectorSupport (gradient I g a) ⊆ tsupport a := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra he
  have hd : mvfderiv I a x = 0 :=
    ((notMem_tsupport_iff_eventuallyEq.mp he).mfderiv_eq («I» := I) (I' := 𝓘(ℝ))).trans
      (mvfderiv_const («I» := I) (0 : ℝ))
  exact hx (by rw [gradient,hd,map_zero])

include hg in
private theorem gradient_regular (ha : ContMDiff I 𝓘(ℝ) ∞ a) :
    ContMDiff I (I).tangent 1 (T% (gradient I g a)) :=
  contMDiffOn_univ.mp (Harmonic.gradient_regular hg.toSmoothMetric isOpen_univ
    (ha.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)))

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

theorem test_swap (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (hc : HasCompactSupport b) :
    let d := fun x => b x * laplacian hg a x - a x * laplacian hg b x
    Integrable d (volumeMeasure hg) ∧ (∫ x, d x ∂volumeMeasure hg) = 0 := by
  have hK : IsCompact (vectorSupport (gradient I g b)) :=
    hc.of_isClosed_subset isClosed_closure gradient_support
  obtain ⟨h₁,_,e₁⟩ := hg.toSmoothMetric.global_parts b₀ (gradient_regular hg ha)
    (hb.of_le (by simp)) (hc.inter_right isClosed_closure)
  obtain ⟨h₂,_,e₂⟩ := hg.toSmoothMetric.global_parts b₀ (gradient_regular hg hb)
    (ha.of_le (by simp)) (hK.inter_left (isClosed_tsupport _))
  have he : (fun x => mvfderiv I b x (gradient I g a x)) =
      (fun x => mvfderiv I a x (gradient I g b x)) :=
    funext fun x => pair_symm hg _ _ x
  rw [he] at e₁
  refine ⟨h₁.sub h₂,?_⟩
  exact (integral_sub h₁ h₂).trans (sub_eq_zero.mpr (e₁.trans e₂.symm))

end Curvature.Green.LogLapse
