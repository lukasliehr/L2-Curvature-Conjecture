import Curvature.Weighted.Elliptic.FilledInverse.Products

/-!
# Direct comparison with the flat Laplacian on each end

Lemma 16.24 (`st:weighted-elliptic-b:filled-inverse`). One finite
constant depending only on the ellipticity and fixed unit estimates
controls both the drift and the operator error. No normalization by
the size of the data or of the function is needed.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real

noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Harmonic (metricMatrix)

def filledPotentialCost (Λ : ℝ) :=
  ENNReal.ofReal (Λ ^ (3/4:ℝ)) * pointConstant (-1/2)

def filledCost (Λ : ℝ) :=
  1 + (driftCost Λ + (matrixCost Λ + driftCost Λ * Ordered.sixCost + filledPotentialCost Λ))

theorem one_le_filledCost (Λ : ℝ) : 1 ≤ filledCost Λ := le_self_add

theorem filledCost_finite (Λ : ℝ) : filledCost Λ < ⊤ := by
  have hc := connectionCost_finite
  have hs := Ordered.sixCost_finite
  have hp := pointConstant_lt_top (-1/2)
  unfold filledCost driftCost matrixCost filledPotentialCost
  finiteness

theorem filledCost_real (Λ : ℝ) :
    1 ≤ (filledCost Λ).toReal ∧ ENNReal.ofReal (filledCost Λ).toReal = filledCost Λ :=
  ⟨by simpa using ENNReal.toReal_mono (filledCost_finite Λ).ne (one_le_filledCost Λ),
    ENNReal.ofReal_toReal (filledCost_finite Λ).ne⟩

private theorem combine (Λ : ℝ) (d Q B T : ℝ≥0∞) :
    matrixCost Λ * d * Q * T + driftCost Λ * d * Q * (Ordered.sixCost * T) +
      ENNReal.ofReal (Λ ^ (3/4:ℝ)) * B * (d * (pointConstant (-1/2) * T)) ≤
      filledCost Λ * d * (Q+B) * T := by
  calc
    _ = (matrixCost Λ + driftCost Λ * Ordered.sixCost) * d * Q * T +
        filledPotentialCost Λ * d * B * T := by unfold filledPotentialCost; ring
    _ ≤ (matrixCost Λ + driftCost Λ * Ordered.sixCost) * d * (Q+B) * T +
        filledPotentialCost Λ * d * (Q+B) * T := by
          exact add_le_add (mul_le_mul_left (mul_le_mul_right le_self_add _) _)
            (mul_le_mul_left (mul_le_mul_right le_add_self _) _)
    _ ≤ _ := by
      rw [← add_mul,← add_mul,← add_mul]
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
        (le_add_self.trans (show _ ≤ filledCost Λ from le_add_self)) _) _) _

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (i : Fin A.ne) {R : ℝ} {V : M → ℝ} {z : X → ℝ}

def error (V : M → ℝ) (R : ℝ) :=
  filledCost A.Λ * ENNReal.ofReal (R^(-1/2:ℝ)) *
    (A.Qg + eLpNorm (fun p => A.w p * V p) 2 A.μ)

theorem error_finite (hV : MemLp (fun p => A.w p * V p) 2 A.μ) (R : ℝ) :
    A.error V R < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top (filledCost_finite _) ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨A.Qg_finite,hV.2⟩)

theorem error_tendsto (hV : MemLp (fun p => A.w p * V p) 2 A.μ) :
    Tendsto (A.error V) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => ENNReal.ofReal (R^(-1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,neg_div] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2))
  have hs := ENNReal.Tendsto.const_mul (a := filledCost A.Λ) ht (.inr (filledCost_finite _).ne)
  have he := ENNReal.Tendsto.mul_const hs
    (.inr (ENNReal.add_lt_top.mpr ⟨A.Qg_finite,hV.2⟩).ne)
  rw [mul_zero,zero_mul] at he
  exact he

theorem filled_drift (V : M → ℝ) (hR : A.R₀ ≤ R) :
    eLpNorm (drift (metricMatrix (A.ends i) g)) 3 (vol (exterior (2*R))) ≤ A.error V R := by
  refine (A.outer_drift i hR).trans (mul_le_mul' (mul_le_mul_left ?_ _) le_self_add)
  exact le_self_add.trans (show _ ≤ filledCost A.Λ from le_add_self)

theorem filled_error (hV : MemLp (fun p => A.w p * V p) 2 A.μ)
    (hR : A.R₀ ≤ R) (hz : MemWeighted ⊤ 2 (-1/2) z) :
    eLpNorm (fun x => weight x * (A.endJ i V z x + Euclidean.laplace z x))
      2 (vol (exterior (2*R))) ≤ A.error V R * ellipticNorm 2 (-1/2) z :=
  (A.products i hV hR hz).trans (combine ..)

theorem filled_inverse (hV : MemLp (fun p => A.w p * V p) 2 A.μ)
    (hR : A.R₀ ≤ R) (hz : LocalSobolev ⊤ 2 z) (ht : ellipticNorm 2 (-1/2) z < ⊤) :
    eLpNorm (drift (metricMatrix (A.ends i) g)) 3 (vol (exterior (2*R))) ≤ A.error V R ∧
    eLpNorm (fun x => weight x * (A.endJ i V z x + Euclidean.laplace z x))
      2 (vol (exterior (2*R))) ≤ A.error V R * ellipticNorm 2 (-1/2) z :=
  ⟨A.filled_drift i V hR,A.filled_error i hV hR (mem_elliptic_iff.mpr ⟨hz,ht⟩)⟩

end Curvature.Weighted.Elliptic.AtlasData
