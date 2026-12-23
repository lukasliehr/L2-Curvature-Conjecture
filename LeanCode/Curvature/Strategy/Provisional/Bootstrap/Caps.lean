import Curvature.Strategy.Provisional.Rows
import Curvature.Strategy.Provisional.Sharp.Cap
import Curvature.Strategy.Provisional.Sharp.Rows

/-!
# The rows at time zero

For `st:fd152-4:bootstrap`. The two area norms of `χ` and `ζ` on the initial section of a face are
the area norms of the cap bounds in the graph labels. With the pointwise cap bounds the second
running row is at most `6Cε_in` at time zero.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Optical
open Optical.InitialCap (areaNorm fieldNorm)
open Optical.NormalData (Event Sign)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The area norms only depend on the metric and not on the comparison constant. -/
private theorem areaNorm_congr {K K' : ℝ} {P : Comparable K} {Q : Comparable K'} (h : P.g = Q.g)
    {k : ℕ} (q : ℝ≥0∞) (F : R₂ → Tensor R₂ 0 k) : areaNorm P q F = areaNorm Q q F := by
  rcases P with ⟨_,g,_,_,_⟩
  rcases Q with ⟨_,g',_,_,_⟩
  change g = g' at h
  subst h
  rfl

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
  {L : PrefixLabels h o} (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ)
include H

/-- The intrinsic norms on the initial section are the area norms in the graph labels. -/
theorem PrefixLabels.area_capNorm {k : ℕ} (F : SlotField k) (q : ℝ≥0∞) :
    areaNorm ((L.branch H σ θ).P₀ c) q (fun y => (L.graphChart σ θ).planeField c F (0,y)) =
      capNorm T σ θ c q F := by
  have hD : D ≤ Bootstrap.ratio (max D Λ) := (le_max_left _ _).trans (Bootstrap.le_ratio _)
  have hK : 2 ≤ Bootstrap.ratio (max D Λ) := Bootstrap.two_le_ratio _
  refine Eq.trans ?_ (L.chartOf_cap H σ θ c hD hK F q)
  refine areaNorm_congr (Q := (L.chartOf H σ θ c hD hK).P 0) (funext fun y => ?_) q _
  exact ((L.chartOf H σ θ c hD hK).P_g (zero_time T) y).symm

/-- The four area norms of `χ` and `ζ` on the initial section are at most `Ca`. -/
theorem CapBounds.cap_norms {p : Profiles} {a C : ℝ} (B : CapBounds L.toLabelCharts p a C) :
    capNorm T σ θ c 2 (chiField T σ θ) + capNorm T σ θ c 4 (chiField T σ θ) +
      (capNorm T σ θ c 2 (zetaField T σ θ) + capNorm T σ θ c 4 (zetaField T σ θ)) ≤
        ENNReal.ofReal (C*a) := by
  let s := L.capSection σ θ c
  let R := capArrays T σ
  have h₀ := L.branch_cap H σ θ c
  have h₁ : s.bilinear (R.chi θ) =
      fun y => (L.graphChart σ θ).planeField c (chiField T σ θ) (0,y) :=
    (congrArg Bootstrap.CapFields.χ h₀).symm.trans
      (funext fun y => L.chi_eq H σ θ c ⟨zero_time T,mem_univ y⟩)
  have h₂ : s.covector (R.zeta θ) =
      fun y => (L.graphChart σ θ).planeField c (zetaField T σ θ) (0,y) :=
    (congrArg Bootstrap.CapFields.zeta h₀).symm.trans
      (funext fun y => L.zeta_eq H σ θ c ⟨zero_time T,mem_univ y⟩)
  have h₃ := (B.rows σ θ c ((L.branch H σ θ).P₀ c) (L.branch_plane H σ θ c)).fields
  refine le_trans ?_ h₃
  rw [← L.area_capNorm H,← L.area_capNorm H,← L.area_capNorm H,← L.area_capNorm H,← h₁,← h₂]
  have h₄ {k : ℕ} (G : R₂ → Tensor R₂ 0 k) : areaNorm ((L.branch H σ θ).P₀ c) 2 G +
      areaNorm ((L.branch H σ θ).P₀ c) 4 G ≤ fieldNorm ((L.branch H σ θ).P₀ c) G := le_add_self
  refine (add_le_add (h₄ _) (h₄ _)).trans ?_
  unfold capFieldRow
  have e₁ (x k b z d n l m : ℝ≥0∞) : x + z ≤ x + k + b + z + d + n + l + m := by
    have h₅ : x + z ≤ x + k + b + z := by
      refine add_le_add_left ?_ z
      exact le_self_add.trans le_self_add
    exact h₅.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  exact e₁ _ _ _ _ _ _ _ _

omit H in
/-- The suprema of `|τ|` and `|b-1|` over the initial section. -/
theorem CapBounds.cap_suprema {p : Profiles} {a C : ℝ} (B : CapBounds L.toLabelCharts p a C) :
    (⨆ (x : Space) (_ : T.v σ (0,x) θ = c), ENNReal.ofReal |PhaseSlab.tau (T.phase σ) (0,x) θ|) ≤
        ENNReal.ofReal (C*a) ∧
      (⨆ (x : Space) (_ : T.v σ (0,x) θ = c), ENNReal.ofReal |T.b σ (0,x) θ - 1|) ≤
        ENNReal.ofReal (C*a) :=
  ⟨iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal (B.pointwise σ θ x).2.2.1,
    iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal (B.pointwise σ θ x).1⟩

/-- The second running row at time zero is at most `6Ca`. -/
theorem CapBounds.initial_row {p : Profiles} {a C : ℝ} (B : CapBounds L.toLabelCharts p a C) :
    runningRow T 1 0 ≤ ENNReal.ofReal (6*(C*a)) := by
  have hC : 0 ≤ C*a := mul_nonneg (zero_le_one.trans B.one_le) B.nonneg
  rw [runningRow_cap]
  refine iSup_le fun σ => iSup_le fun θ => iSup_le fun c => ?_
  obtain ⟨h₁,h₂⟩ := B.cap_suprema σ θ c
  refine (add_le_add (add_le_add (B.cap_norms H σ θ c) h₁) h₂).trans ?_
  rw [← ENNReal.ofReal_add hC hC,← ENNReal.ofReal_add (add_nonneg hC hC) hC]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Curvature.Strategy.Provisional
