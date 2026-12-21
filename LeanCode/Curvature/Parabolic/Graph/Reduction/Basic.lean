import Curvature.Parabolic.Graph.CoefficientMap.Cost
import Curvature.Parabolic.Graph.CoefficientMap.Jet
import Curvature.Parabolic.Coefficients
import Curvature.Parabolic.Composition.Array.Fixed
import Curvature.Parabolic.Translation.Smooth

/-!
# Uniform data for the geometric graph construction

Proposition `sc:parabolic:geometric-reduction`. The open parameter
domain may be empty or have dimension zero. Use the same height
offset, radius and order-six bounds for the whole family.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction
open Sobolev (Domain Hs axis)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000

def η := epsilon Coefficients.δ₀
def C (K M : ℝ) := Coefficient.cost 5 (Coefficients.ρ K) M
def time (K r M : ℝ) :=
  Coefficients.Tstar (Composition.arrayConstant Coefficients.Five) K r η (C K M)

theorem η_pos : 0 < η := epsilon_pos Coefficients.δ₀_pos
theorem time_pos (K r M : ℝ) : 0 < time K r M :=
  Coefficients.Tstar_pos _ _ _ _ η_pos
theorem time_le (K r M : ℝ) : time K r M ≤ 1 :=
  (Coefficients.le_Tstar.mp (le_refl (time K r M))).1

def initialSlope (v : H 6) (y : Plane) : Plane :=
  WithLp.toLp 2 fun i => fderiv ℝ (Hs.realRepresentative v) y (axis i)

def orderSix : H ((6:ℕ):ℝ) →L[ℝ] H 6 := realLower (by norm_num) 2 ℝ

structure Family (d : ℕ) where
  Λ : Set (Domain d)
  isOpen : IsOpen Λ
  c : ℝ
  K : ℝ
  r : ℝ
  M : ℝ
  K_nonneg : 0 ≤ K
  r_pos : 0 < r
  M_nonneg : 0 ≤ M
  g : Domain d → Field
  k : Domain d → Field
  joint_smooth : ContDiffOn ℝ ∞ (fun z : Domain d × Ambient => (g z.1 z.2,k z.1 z.2)) (Λ ×ˢ univ)
  data : ∀ l ∈ Λ, Data r (g l) (k l)
  small : ∀ l ∈ Λ, deviation (g l) ≤ η
  size_le : ∀ l ∈ Λ, size 6 (g l) (k l) ≤ M
  v : ∀ j : ℕ, Domain d → H (j:ℝ)
  smooth : ∀ j, ContDiffOn ℝ ∞ (v j) Λ
  common : ∀ j l, l ∈ Λ → realLower (Nat.cast_nonneg j) 2 ℝ (v j l) =
    realLower (by norm_num : (0:ℝ) ≤ ((0:ℕ):ℝ)) 2 ℝ (v 0 l)
  norm_le : ∀ l ∈ Λ, ‖v 6 l‖ ≤ K
  slope_le : ∀ l ∈ Λ, ∀ y, ‖initialSlope (orderSix (v 6 l)) y‖ ≤ η

def shift (c : ℝ) (h : Plane) (w : Coefficients.Domain) : Coefficients.Domain :=
  (c+w.1,w.2.1+h,w.2.2)

def orderedEntries : RicciCoordinates.Mat 2 →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun ij => u ij.1 ij.2
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def flatten : Coefficient.Output →L[ℝ] Mat :=
  orderedEntries ∘L (selfAdjoint.submodule ℝ (RicciCoordinates.Mat 2)).subtypeL ∘L
    (WithLp.fstL 1 ℝ _ _)

def scalar := WithLp.sndL 1 ℝ (Einstein.Sym 2) ℝ

def a (g k : Field) (c : ℝ) (h : Plane) : Coefficients.Domain → Mat :=
  flatten ∘ (Coefficient.coeff ∘ Coefficient.J g k) ∘ shift c h

def b (g k : Field) (c : ℝ) (h : Plane) : Coefficients.Domain → ℝ :=
  scalar ∘ (Coefficient.coeff ∘ Coefficient.J g k) ∘ shift c h

namespace Family
variable {d : ℕ} (F : Family d)

def P := F.Λ ×ˢ ball (0:Plane) 1
def trace (p : Domain d × Plane) : H 6 := realTranslate 6 p.2 ℝ (orderSix (F.v 6 p.1))
def A (p : Domain d × Plane) := a (F.g p.1) (F.k p.1) F.c p.2
def B (p : Domain d × Plane) := b (F.g p.1) (F.k p.1) F.c p.2
def T := time F.K F.r F.M

theorem T_pos : 0 < F.T := time_pos _ _ _
theorem T_le : F.T ≤ 1 := time_le _ _ _
theorem open_P : IsOpen F.P := F.isOpen.prod isOpen_ball

end Family
end Curvature.Parabolic.Graph.Reduction
