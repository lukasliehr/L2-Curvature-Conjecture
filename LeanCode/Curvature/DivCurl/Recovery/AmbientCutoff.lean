import Curvature.DivCurl.Recovery.Insertion
import Curvature.DivCurl.Recovery.ProductCutoff
import Curvature.DivCurl.Recovery.TensorCutoff

/-!
# Fourth and sixth norms of the restricted ambient jets

For `st:a21-intrinsic-recovery:bounds`, apply the first cutoff estimate
to all normal subsets at order `a`. Only the second norms of the two
successive ambient jets and the fourth norm of the second form occur.
In particular no global second norm of the second form is used.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Harmonic (X)
open Recovery

universe u k

local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

def ambientCost (a : ℕ) (r S N B : ℝ) : ℝ :=
  let n := Fintype.card (Finset (Fin (4+a)))
  listBound n (S * Real.sqrt N) (1 + r⁻¹) (2^(4+a) * B)
    (productCost n (insertionCost a) (2^(4+(a+1)) * B) (Real.sqrt B))

theorem one_le_ambientCost (a : ℕ) (r S N B : ℝ) : 1 ≤ ambientCost a r S N B :=
  one_le_listBound _ _ _ _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M : Type u} {Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace K Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {B : ℝ}

theorem u_l2_of_bound (a : ℕ) (hW : h.WSize b₀ a 2 ≤ ENNReal.ofReal B) :
    eLpNorm (h.u a) 2 (h.spatial.spatialVolume b₀) ≤
      ENNReal.ofReal (2^(4+a) * B) := by
  rw [← h.spatial.scalarLp_univ, ENNReal.ofReal_mul (by positivity)]
  exact (h.u_l2 b₀ a).trans (mul_le_mul_right hW _)

theorem k_four_of_square (hB : 0 ≤ B)
    (hk : h.spatial.tensorLp b₀ 4 univ h.kTensor ^ 2 ≤ ENNReal.ofReal B) :
    eLpNorm h.kLength 4 (h.spatial.spatialVolume b₀) ≤ ENNReal.ofReal (Real.sqrt B) := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt hB]
  rw [IsRiemannian.tensorLp,h.spatial.scalarLp_univ] at hk
  exact hk

theorem ambient_cutoff_sq (c : h.spatial.CutoffSequence) (a : ℕ) (hB : 0 ≤ B)
    (hW' : h.WSize b₀ (a+1) 2 ≤ ENNReal.ofReal B)
    (hk : h.spatial.tensorLp b₀ 4 univ h.kTensor ^ 2 ≤ ENNReal.ofReal B) (n : ℕ) :
    let μ := h.spatial.spatialVolume b₀
    let G := fun τ x => h.spatial.tensorNorm
      (Tensor.covariantDerivative Initial.basis h.spatial.toSmoothMetric (h.U a τ) x)
    let X := cutoffSum μ (c.χ n) G
    X ^ 2 ≤ productCost (Fintype.card (Finset (Fin (4+a)))) (insertionCost a)
      (2^(4+(a+1)) * B) (Real.sqrt B) *
        (1 + (eLpNorm (c.χ n * h.u a) 4 μ).toReal ^ 2 + X) := by
  intro μ G X
  have hw := h.spatial.spatialVolume_measurable b₀ (h.u_continuous (a+1)).measurable
  have hc : Continuous (c.χ n * h.u a) := (c.regular n).continuous.mul (h.u_continuous a)
  have hm := h.spatial.spatialVolume_measurable b₀ hc.measurable
  have hz := (compact_memLp h.spatial b₀ 4 hc
    ((c.compact n).mul_right (f' := h.u a))).2
  exact cutoff_product (μ := μ) (G := G) (z := h.u a) (χ := c.χ n)
    (insertionCost_nonneg a) (by positivity) (Real.sqrt_nonneg B) (c.bounds n)
    (h.u_nonneg (a+1)) hw (h.measurable_kLength b₀) hm (h.u_l2_of_bound (a+1) hW')
    (h.k_four_of_square hB hk) hz (fun _ _ => Real.sqrt_nonneg _)
    (h.sum_U_deriv_le Initial.basis a)

variable [T2Space M] {r S N : ℝ} {ι : Type k} {p : ι → M}

/-- The first application of the finite-family cutoff argument, with
one explicit constant for all uncut derivative and length estimates. -/
theorem ambient_cutoff (cover : Sequence.ControlledCover.{u,0,0,k} h.spatial r S N p)
    (c : h.spatial.CutoffSequence) (a : ℕ) (hB : 0 ≤ B)
    (hW : h.WSize b₀ a 2 ≤ ENNReal.ofReal B)
    (hW' : h.WSize b₀ (a+1) 2 ≤ ENNReal.ofReal B)
    (hk : h.spatial.tensorLp b₀ 4 univ h.kTensor ^ 2 ≤ ENNReal.ofReal B) :
    let H := ENNReal.ofReal (ambientCost a r S N B)
    (∀ τ, h.spatial.tensorLp b₀ 2 univ
      (Tensor.covariantDerivative Initial.basis h.spatial.toSmoothMetric (h.U a τ)) ≤ H) ∧
    h.spatial.scalarLp b₀ 6 univ (h.u a) ≤ H ∧ h.spatial.scalarLp b₀ 4 univ (h.u a) ≤ H := by
  simp only [IsRiemannian.tensorLp,h.spatial.scalarLp_univ]
  exact tensor_cutoff cover c (d := fun τ : Finset (Fin (4+a)) => 4+a-τ.card)
    (h.U a) (h.U_regular Initial.basis a) (by positivity : 0 ≤ 2^(4+a) * B)
    (h.u_l2_of_bound a hW) (.of_forall (h.ambient_cutoff_sq c a hB hW' hk))

end Curvature.DivCurl.MaximalVacuum
