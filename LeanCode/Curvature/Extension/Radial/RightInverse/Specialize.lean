import Curvature.Extension.Radial.RightInverse.Real
import Curvature.Extension.Radial.Profiles

/-!
# Scalar gain on individual kernel entries

Specialization of the homogeneous scalar convolution theorem to the
entries of the two kernels of the radial construction.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial

open Weighted Classical

/-- The scalar estimate consumed by the array lift. -/
def ScalarBound : Prop := ∀ {d : ℕ} {K : X → ℂ},
  d = 1 ∨ d = 2 → Homogeneous ((d : ℤ) - 3) K → K 0 = 0 →
    (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) → WeightedGain d K

namespace ScalarBound

variable (H : ScalarBound) {d : ℕ} {K : X → ℝ} {ν : ℝ}

theorem gain (H : ScalarBound) (hd : d = 1 ∨ d = 2) (hK : Homogeneous ((d : ℤ) - 3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) :
    WeightedGain d (RealGain.embed K) := by
  refine H hd ?_ (by simp [RealGain.embed, h0]) ?_
  · intro r hr x hx
    rw [RealGain.embed, RealGain.embed, hK r hr x hx, smul_eq_mul, Complex.ofReal_mul,
      Complex.real_smul]
  · exact fun x hx => Complex.ofRealCLM.contDiff.contDiffAt.comp x (hc x hx)

def operator (H : ScalarBound) (hd : d = 1 ∨ d = 2) (hK : Homogeneous ((d : ℤ) - 3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (he : (d : ℝ) - 5 / 2 = ν) : Z ℝ →L[ℝ] Ordered ℝ d ν :=
  he ▸ RealGain.operator (H.gain hd hK h0 hc)

theorem operator_repr (H : ScalarBound) (hd : d = 1 ∨ d = 2)
    (hK : Homogeneous ((d : ℤ) - 3) K) (h0 : K 0 = 0)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (he : (d : ℝ) - 5 / 2 = ν) (u : Z ℝ) :
    (H.operator hd hK h0 hc he u).repr =ᵐ[volume] fun x => ∫ y, K (x - y) * u.repr y := by
  subst ν
  exact RealGain.operator_repr _ _

def scalar (H : ScalarBound) (a : Dir) (i j : Spatial) : Z ℝ →L[ℝ] A ℝ :=
  H.operator (d := 2) (.inr rfl) (K := fun x => K₂ a x 1 i j)
    (K₂_entries a i j).1 (K₂_entries a i j).2.1 (K₂_entries a i j).2.2.1 (by norm_num)

def column (H : ScalarBound) (a : Dir) (k i j : Spatial) : Z ℝ →L[ℝ] Classical.T ℝ :=
  H.operator (d := 1) (.inl rfl) (K := fun x => kernelColumn a k x i j)
    (K₁_entries a k i j).1 (K₁_entries a k i j).2.1 (K₁_entries a k i j).2.2.1 (by norm_num)

theorem scalar_repr (H : ScalarBound) (a : Dir) (i j : Spatial) (u : Z ℝ) :
    (H.scalar a i j u).repr =ᵐ[volume] fun x => ∫ y, K₂ a (x - y) (u.repr y) i j := by
  refine (H.operator_repr (d := 2) (.inr rfl) (K := fun x => K₂ a x 1 i j)
    (K₂_entries a i j).1 (K₂_entries a i j).2.1 (K₂_entries a i j).2.2.1
    (ν := -1/2) (by norm_num) u).trans (.of_forall fun x => ?_)
  apply integral_congr_ae
  filter_upwards with y
  rw [K₂_apply, K₂_apply, one_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem column_repr (H : ScalarBound) (a : Dir) (k i j : Spatial) (u : Z ℝ) :
    (H.column a k i j u).repr =ᵐ[volume]
      fun x => ∫ y, kernelColumn a k (x - y) i j * u.repr y :=
  H.operator_repr (d := 1) (.inl rfl) (K := fun x => kernelColumn a k x i j)
    (K₁_entries a k i j).1 (K₁_entries a k i j).2.1 (K₁_entries a k i j).2.2.1 (by norm_num) u

include H in
theorem column_integrable (a : Dir) (k i j : Spatial) (u : Z ℝ) :
    ∀ᵐ x ∂volume, Integrable (fun y => kernelColumn a k (x - y) i j * u.repr y) :=
  RealGain.integrable (H.gain (d := 1) (.inl rfl) (K := fun x => kernelColumn a k x i j)
    (K₁_entries a k i j).1 (K₁_entries a k i j).2.1 (K₁_entries a k i j).2.2.1) u

end ScalarBound
end Curvature.Extension.Radial
