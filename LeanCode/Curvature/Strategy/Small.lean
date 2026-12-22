import Curvature.Strategy.Datum
import Curvature.Strategy.Inverse
import Curvature.Strategy.Weak

/-!
# Small Coulomb slabs

Definition `st:strategyoftheproof:setting`, items (S1) to (S5). The slab and its frame are
bundled in `Slab`. Its initial leaf is a small datum of size `ε`, the spatial connection
satisfies the Coulomb condition on every leaf, and the initial frame quantities are bounded
by `C ε` in `L²`. The derivatives of the potential on the initial leaf are the one-sided
traces of its weak derivatives, which have to exist as `L²` functions.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open DivCurl (arrayNorm)

local notation "A₄" => 𝓡∂ 4

universe u

namespace Slab

variable (S : Slab.{u})

/-- The function `b` is the trace at the initial leaf of the derivative of `B` along the word
`w`, taken on the open prefix up to the time `s`. -/
def InitialValue (s : ℝ) (w : List (Fin 4)) (B : S.M → ℝ) (b : S.Leaf S.zero → ℝ) : Prop :=
  ∃ F, S.Represents s w B F ∧ S.Trace (Ioo 0 s) 0 F b

/-- The bound (S5) for the initial frame. The arrays `b₁` and `b₂` are the traces of the
derivatives `∂B` and `∂𝛛B` of the potential. -/
structure InitialFrame (s : ℝ) (B : Fin 3 × Pair → S.M → ℝ)
    (b₁ : Fin 3 × Fin 3 × Pair → S.Leaf S.zero → ℝ)
    (b₂ : Fin 3 × Fin 4 × Fin 3 × Pair → S.Leaf S.zero → ℝ) (δ : ℝ) : Prop where
  potential : S.IsPotential (Icc 0 s) B
  first : ∀ a, S.InitialValue s [a.1.succ] (B a.2) (b₁ a)
  second : ∀ a, S.InitialValue s [a.1.succ,a.2.1] (B a.2.2) (b₂ a)
  first_two : ∀ a, MemLp (b₁ a) 2 (S.μ S.zero)
  second_two : ∀ a, MemLp (b₂ a) 2 (S.μ S.zero)
  bound : S.slice 2 (S.len S.A) 0 + S.slice 2 (S.len (S.full S.A)) 0 +
      S.slice 2 (S.len (S.grad S.A₀)) 0 +
      eLpNorm (fun z => arrayNorm fun a => b₁ a z) 2 (S.μ S.zero) +
      eLpNorm (fun z => arrayNorm fun a => b₂ a z) 2 (S.μ S.zero) ≤ ENNReal.ofReal δ

/-- The Coulomb condition (S4), written with the lowered connection entries. -/
theorem coulomb_iff : S.setting.Coulomb ↔ ∀ (p : S.M) (j l : Fin 3),
    ∑ i : Fin 3, S.d i.succ (S.conn i.succ j.succ l.succ) p -
      ∑ i : Fin 3, ∑ m : Fin 3, S.conn i.succ m.succ i.succ p *
        S.conn m.succ j.succ l.succ p = 0 := by
  have hs (μ : Fin 4) (j l : Fin 3) (q : S.M) :
      S.conn μ j.succ l.succ q = S.setting.A μ q j.succ l.succ := by
    change Connection.sign j.succ * _ = _
    rw [Connection.sign,if_neg (Fin.succ_ne_zero j),one_mul]
  rw [Connection.Setting.coulomb_iff]
  refine forall_congr' fun p => forall_congr' fun j => forall_congr' fun l => ?_
  rw [Finset.sum_sub_distrib]
  have h₁ (i : Fin 3) : Connection.D A₄ (S.setting.e i.succ)
      (fun q => S.setting.r i q j l) p = S.d i.succ (S.conn i.succ j.succ l.succ) p :=
    congrArg (fun f => Connection.D A₄ (S.e i.succ) f p) (funext fun q => (hs i.succ j l q).symm)
  have h₂ (i : Fin 3) : S.setting.Aform p (S.setting.spatialDerivative p (S.setting.e i.succ p) i)
      j.succ l.succ = ∑ m : Fin 3, S.conn i.succ m.succ i.succ p * S.conn m.succ j.succ l.succ p := by
    rw [S.setting.spatialDerivative_eq,map_sum,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul,Matrix.smul_apply,smul_eq_mul,hs,hs]
    rfl
  simp only [h₁,h₂]

end Slab

/-- An `ε`-small Coulomb slab over `[0,τ]`, with initial constant `C`. -/
structure Small (S : Slab.{u}) (C ε : ℝ) : Prop where
  constant : 1 ≤ C
  size : ε ∈ Ioc 0 1
  time : S.τ ≤ 1
  connected : ConnectedSpace (S.Leaf S.zero)
  data : Reduction.SmallData (S.datum S.zero connected) ε
  coulomb : S.setting.Coulomb
  initial : ∃ s ∈ Ioc 0 S.τ, ∃ B b₁ b₂, S.InitialFrame s B b₁ b₂ (C * ε)

end Curvature.Strategy
