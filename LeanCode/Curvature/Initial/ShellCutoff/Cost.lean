import Curvature.Initial.ShellCutoff.Product
import Curvature.Measure.TestConvolution

/-!
# Cutoff profile through a prescribed order

The scalar cutoff is fixed before the input is chosen. Only suprema
of its Cartesian derivatives through the order in question enter
the bound, including the zeroth order.
-/

open Filter Metric Set
open scoped ContDiff Real Topology
noncomputable section

namespace Curvature.Initial.ShellCutoff
open Parabolic.Graph (Ambient)
open Sobolev (directional axis)

variable {j i : ℕ}

def through (C : ℕ → ℝ) (j : ℕ) := ⨆ n : Fin (j+1), |C n|

theorem through_le (C : ℕ → ℝ) (hi : i ≤ j) : |C i| ≤ through C j :=
  le_ciSup (f := fun n : Fin (j+1) => |C n|) (Finite.bddAbove_range _)
    ⟨i,Nat.lt_succ_of_le hi⟩

theorem through_nonneg (C : ℕ → ℝ) (j : ℕ) : 0 ≤ through C j :=
  (abs_nonneg _).trans (through_le C le_rfl)

def profile (φ : CutoffData.Spatial) (j : ℕ) :=
  ⨆ b : Fin j → Fin 3, ⨆ x, |partialWord (List.ofFn b) φ.φ x|

theorem profile_bound (φ : CutoffData.Spatial) (k : Word) (x : Ambient) :
    |partialWord k φ.φ x| ≤ profile φ k.length := by
  have hc := (Sobolev.directional_contDiff φ.smooth (k.map axis)).continuous
  have hk := Sobolev.compact_directional φ.smooth φ.compact (k.map axis)
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuous hc
  have hb : BddAbove (range fun y => |partialWord k φ.φ y|) := by
    refine ⟨D,?_⟩
    rintro _ ⟨y,rfl⟩
    exact (Real.norm_eq_abs _).symm.trans_le (hD y)
  exact (le_ciSup hb x).trans <| by
    have hh := le_ciSup (f := fun b : Fin k.length → Fin 3 =>
      ⨆ y, |partialWord (List.ofFn b) φ.φ y|) (Finite.bddAbove_range _) k.get
    rwa [List.ofFn_get] at hh

theorem profile_le (φ : CutoffData.Spatial) (k : Word) (hk : k.length ≤ j) (x : Ambient) :
    |partialWord k φ.φ x| ≤ through (profile φ) j :=
  (profile_bound φ k x).trans ((le_abs_self _).trans (through_le _ hk))

def cost (φ : CutoffData.Spatial) (C : ℕ → ℝ) (j : ℕ) :=
  √((3:ℝ)^j) * 2^j * through C j * through (profile φ) j

theorem cost_nonneg (φ : CutoffData.Spatial) (C : ℕ → ℝ) (j : ℕ) : 0 ≤ cost φ C j := by
  have hC := through_nonneg C j
  have hp := through_nonneg (profile φ) j
  unfold cost
  positivity

theorem cost_congr {φ ψ : CutoffData.Spatial} {C D : ℕ → ℝ}
    (hφ : ∀ i ≤ j, profile φ i = profile ψ i) (hC : ∀ i ≤ j, C i = D i) :
    cost φ C j = cost ψ D j := by
  have he {f g : ℕ → ℝ} (h : ∀ i ≤ j, f i = g i) : through f j = through g j :=
    iSup_congr fun i => congrArg (|·|) (h i (Nat.le_of_lt_succ i.isLt))
  rw [cost,cost,he hC,he hφ]

end Curvature.Initial.ShellCutoff
