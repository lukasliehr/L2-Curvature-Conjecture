import Curvature.Sharp.OffDiagonal.Frame
import Curvature.Heat.Matrices

/-!
# Comparison matrices for three real tensor resolutions

Lemma `st:sharp-b:offdiag`. The two geometric directions use the
same heat profile and spectral cutoff on every leaf. The two
comparisons with the unweighted list blocks have a common matrix
depending on the geometry only through the specified K and rank.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Sharp.OffDiagonal
open Frame (Leaf)
open Heat (Profiles)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {K : ℝ} {r : ℕ} (C : Cutoff) (p : Profiles) (L : Leaf K)

theorem op_enorm (g : Heat.Symbol) (x : L.Pivot r) :
    ‖Bands.op L r g x‖ₑ = ‖((L.bundle r).realForm L.P).op g (Bands.iso L r x)‖ₑ :=
  (Bands.iso L r).symm.enorm_map (((L.bundle r).realForm L.P).op g (Bands.iso L r x))

theorem heat (x : L.Pivot r) (j : ℕ) :
    Bands.a L p x j ≤ ∑' k, ENNReal.ofReal (p.M j k) * Bands.b L C x k := by
  have h := (p.real_matrices C ((L.bundle r).realForm L.P)).heat j (Bands.iso L r x)
  simp only [Bands.a,Bands.b,Bands.heat_eq,Bands.spectral_eq,op_enorm]
  exact h

theorem band (x : L.Pivot r) (k : ℕ) :
    Bands.b L C x k ≤ ∑' j, ENNReal.ofReal (p.M' k j) * Bands.a L p x j := by
  have h := (p.real_matrices C ((L.bundle r).realForm L.P)).band k (Bands.iso L r x)
  simp only [Bands.a,Bands.b,Bands.heat_eq,Bands.spectral_eq,op_enorm]
  exact h

theorem columns (K : ℝ) (r : ℕ) (k : ℕ) :
    (∑' j, ENNReal.ofReal (p.M j k)) ≤ ENNReal.ofReal p.K₀ ∧
    (∑' j, ENNReal.ofReal (p.M' j k)) ≤ ENNReal.ofReal p.K₀' ∧
    (∑' j, W (C₁ K r) j k) ≤ ENNReal.ofReal (C₁ K r * (3+2*√2)) := by
  rw [ENNReal.ofReal_mul (zero_le_one.trans (one_le_C₁ K r))]
  exact ⟨p.M_column_enorm k,p.M'_column_enorm k,W_column _ k⟩

theorem off_diagonal (hL : L.density) (x : L.Pivot r) (j : ℕ) :
    Bands.a L p x j ≤ (∑' k, ENNReal.ofReal (p.M j k) * Bands.b L C x k) ∧
    Bands.b L C x j ≤ (∑' k, ENNReal.ofReal (p.M' j k) * Bands.a L p x k) ∧
    Bands.d L C x j ≤ (∑' k, W (C₁ K r) j k * Bands.b L C x k) ∧
    Bands.b L C x j ≤ (∑' k, W (C₁ K r) j k * Bands.d L C x k) :=
  ⟨heat C p L x j,band C p L x j,read C L r hL x j,unread C L r hL x j⟩

end Curvature.Sharp.OffDiagonal
