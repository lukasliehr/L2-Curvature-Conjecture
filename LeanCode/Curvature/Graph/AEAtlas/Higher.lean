import Curvature.Graph.AEAtlas.Pointwise
import Curvature.Graph.AEAtlas.Scale
import Curvature.Graph.AEAtlas.Transition

/-!
# Uniform higher and ellipticity bounds on the auxiliary charts

All bounds use the fixed affine scales. The order-j estimate uses
only the input cap at that same order. No count of members of the
family occurs.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph.AEAtlas

open Harmonic (X metricMatrix)
open WaveAtlas (Layout Input Enlargement higherSize array derivative)
open Weighted (unweightedNorm)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {r R H Λ M : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {e : OpenPartialHomeomorph Y X}

namespace Patch

variable (T : Patch E e)

def cost (m : ℕ) := Scale.factor T.s 1 m + Scale.factor T.s 0 m

omit [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y] in
theorem cost_nonneg (m : ℕ) : 0 ≤ T.cost m :=
  add_nonneg (Scale.factor_nonneg T.pos 1 m) (Scale.factor_nonneg T.pos 0 m)

theorem higher [NoncompactSpace Y] (P : Input L A Λ M B) (h : Enlargement L E)
    (α : A) (m : ℕ) : higherSize (Weighted.ball 3) e (P.g α) (P.k α) m ≤
      ENNReal.ofReal (T.cost m * B m) := by
  let V := WaveAtlas.Domains.D r H T.i
  have hb : higherSize V (E.θ T.i) (P.g α) (P.k α) m ≤ ENNReal.ofReal (B m) := by
    unfold V
    cases T.i with
    | none => exact P.higher_end α h m
    | some i => exact P.higher_core α h i.val m
  obtain ⟨_,hk,hg⟩ := P.regular_array α (E.θ_atlas T.i) (E.θ_target T.i)
  have hc : (Weighted.ball 3 : Set X) ⊆ e.target := (WaveAtlas.ball_eq _).le.trans T.target.ge
  have h₁ := Scale.bound (k := 1) T.pos
    (Weighted.classical_localSobolev (hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)))
    T.maps (g := derivative e (P.g α)) (fun _ hx => T.gradients (P.metric_smooth α) (hc hx))
  have h₂ := Scale.bound (k := 0) T.pos
    (Weighted.classical_localSobolev (hk.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)))
    T.maps (g := array e (P.k α)) (fun _ hx => T.values _ (hc hx))
  rw [ENNReal.ofReal_mul (T.cost_nonneg m)]
  refine (add_le_add h₁ h₂).trans (le_trans ?_ (mul_le_mul_right hb _))
  rw [higherSize,mul_add]
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
    (Scale.factor_nonneg T.pos 0 m))) _) (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (Scale.factor_nonneg T.pos 1 m))) _)

end Patch

namespace Geometry

variable (G : Geometry E)

def multiplier (m : ℕ) := 1 + ∑ i, (G.patch i).cost m

theorem one_le (m : ℕ) : 1 ≤ G.multiplier m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (G.patch i).cost_nonneg m)

theorem cost_le (i : Fin G.core.nc) (m : ℕ) : (G.patch i).cost m ≤ G.multiplier m :=
  (Finset.single_le_sum (f := fun j => (G.patch j).cost m)
    (fun j _ => (G.patch j).cost_nonneg m) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

def ellipticity (Λ : ℝ) := Λ + ∑ i, max 0 ((G.patch i).ellipticity Λ)

theorem original_le (Λ : ℝ) : Λ ≤ G.ellipticity Λ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)

theorem ellipticity_le (hΛ : 1 ≤ Λ) (i : Fin G.core.nc) :
    (G.patch i).ellipticity Λ ≤ G.ellipticity Λ :=
  (le_max_right _ _).trans ((Finset.single_le_sum
    (f := fun j => max 0 ((G.patch j).ellipticity Λ)) (fun _ _ => le_max_left _ _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (zero_le_one.trans hΛ)))

theorem comparison {g : BilinearField S Y} (hc : E.Controlled g Λ) (q : G.core.Index) :
    Harmonic.Comparison g (G.core.chart q) (G.ellipticity Λ) := by
  cases q with
  | inl i =>
    change Harmonic.Comparison g (G.core.ends i) _
    rw [G.main i]
    exact (hc.increase (G.original_le Λ)).chart_comparison none
  | inr i => exact (G.patch i).comparison hc (G.ellipticity_le hc.lower i)

theorem green {g : BilinearField S Y} (hc : E.Controlled g Λ) (q : G.core.Index) :
    Green.Comparison g (G.core.chart q) (G.core.chart q).source (G.ellipticity Λ) := by
  refine ⟨Subset.rfl,hc.lower.trans (G.original_le _),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact G.comparison hc q _ ((G.core.chart q).map_source hx)

theorem higher [NoncompactSpace Y] (P : Input L A Λ M B) (h : Enlargement L E)
    (α : A) (q : G.core.Index) (m : ℕ) :
    higherSize (domain G.core q) (G.core.chart q) (P.g α) (P.k α) m ≤
      ENNReal.ofReal (G.multiplier m * B m) := by
  cases q with
  | inl i =>
    rw [domain_end,G.radius]
    change higherSize _ (G.core.ends i) _ _ _ ≤ _
    rw [G.main]
    exact (P.higher_end α h m).trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (P.higher _) (G.one_le m)))
  | inr i =>
    rw [domain_core]
    exact ((G.patch i).higher P h α m).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (G.cost_le i m) (P.higher _)))

end Geometry
end Curvature.Graph.AEAtlas
