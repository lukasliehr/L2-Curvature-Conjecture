import Curvature.Initial.GlobalGram.Short

/-!
# Realizing the scalar synthesis in L²

For `st:scalar-assembly:global-Gram-thm`, (P6) first gives
membership on every shell. Use the finite decomposition on the
given integral domain, before making any assertion about the
boundedness of that map. Testing a pair of unrestricted pieces
uses a single bounded-frequency input containing both of them.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram
open FIO (Scalar)
open ScalarAssembly (Phase P6 pair pair_eq block finite_blocks)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Inversion (Seed Sign Amplitude)

variable {g : Field} {u : Seed} {R₀ R : ℝ} {a : Phase g u R₀}
    {σ : Sign} {b : Amplitude} {hb : Bounded b} (h : P6 a σ hb R)
include h

theorem mem (v : D) : MemLp (a.T σ hb v) 2 volume := by
  obtain ⟨n,hs,_⟩ := finite_blocks v
  rw [← hs,map_sum]
  exact memLp_finsetSum' _ fun j _ => h.mem v j

def realize : Map where
  toFun v := (mem h v).toLp _
  map_add' v w := by
    refine Lp.ext ((mem h (v+w)).coeFn_toLp.trans
      (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
    rw [map_add]
    exact ((mem h v).coeFn_toLp.add (mem h w).coeFn_toLp).symm
  map_smul' c v := by
    refine Lp.ext ((mem h (c • v)).coeFn_toLp.trans
      (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm))
    rw [map_smul]
    exact ((mem h v).coeFn_toLp.const_smul c).symm

theorem realize_ae (v : D) : ⇑(realize h v) =ᵐ[volume] a.T σ hb v := (mem h v).coeFn_toLp

theorem realize_norm (v : D) : ‖realize h v‖ = lpNorm (a.T σ hb v) 2 volume :=
  (Lp.norm_toLp _ (mem h v)).trans (toReal_eLpNorm (mem h v).1)

theorem realize_pair (v w : D) : ⟪realize h w,realize h v⟫_ℂ = pair (a.T σ hb v) (a.T σ hb w) :=
  (pair_eq (mem h v) (mem h w)).symm

theorem realize_long (f : Scalar) (j k l : ℕ) (hl : 6*l < j-k) :
    ‖entry (realize h) f j k‖ ≤
      R * ((2:ℝ)^l)⁻¹ * ‖(piece f j).val‖ * ‖(piece f k).val‖ := by
  let I : Finset ℕ := {j,k}
  have hh := h.bound (part f I) j k l (by omega) hl
  rw [block_part f (show j ∈ I by simp [I]),block_part f (show k ∈ I by simp [I])] at hh
  rw [entry,realize_pair]
  exact hh

end Curvature.Initial.GlobalGram
