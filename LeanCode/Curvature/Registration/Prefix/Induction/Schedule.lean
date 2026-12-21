import Curvature.Registration.Prefix.Induction.Advance

/-!
# Uniform constants for every prefix and every registered family

The choice at order j uses the bounds through j and the previous
stage. Its definition does not contain a physical prefix, the top
order of a prefix, a family, or an index type. The proof carries both
arbitrary countable families and the families of centres supplied
by the registration theorem.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Induction
open Sequence (ellTwo)
open Extension.Classical (Choices Setup)

universe u v w z a b k
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ Tlow : ℝ} {m j : ℕ}
    {V : Family.Witness.{u,v,w,z,a,b} s cStar Cext M}
    {A : NormalizedInput.{a,b} s cStar Cext M η}
    {B : Terminal.Bounds.{a,b,z,z,v,w} A}
    {P : Parameters V A B} {hK : 0 ≤ K} {hv : 0 < v₀}
    {X : PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m}
    {l t : X.W.J} {hlt : l < t} {ι : Type k} (Z : P.Registered hK hv X l t hlt ι)

def schedule (P : Parameters V A B) (hK : 0 ≤ K) (hv : 0 < v₀) (Tlow : ℝ)
    (init : ℕ → ℝ) : ℕ → Stage
  | 0 => ⟨1,P.τg,le_rfl,P.τg_range.1⟩
  | j+1 => (rates P (j+1) (init (j+1))).advance (j+1) (schedule P hK hv Tlow init j)
      η (span P hK hv) Tlow P.size.1

section
variable (P : Parameters V A B) (hK : 0 ≤ K) (hv : 0 < v₀) (Tlow : ℝ) (init : ℕ → ℝ)
local notation "stage" => schedule P hK hv Tlow init

theorem width_decreasing (j : ℕ) : (stage (j+1)).τ ≤ (stage j).τ :=
  (rates P (j+1) (init (j+1))).τ_le _ (stage j) _

theorem width_range (j : ℕ) : (stage j).τ ∈ Ioc (0:ℝ) P.τg := by
  refine ⟨(stage j).positive,?_⟩
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (width_decreasing P hK hv Tlow init j).trans ih

theorem constant_increasing (j : ℕ) : (stage j).C ≤ (stage (j+1)).C :=
  (rates P (j+1) (init (j+1))).C_le _ (stage j) _ _ _ _

end

section

variable (P : Parameters V A B) (hK : 0 ≤ K) (hv : 0 < v₀)
    (X : PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m)
    (init : ℕ → ℝ)
    (hi : ∀ p : ℕ, 1 ≤ p → p ≤ m → X.h p X.start ≤ init p * X.Q p)
local notation "stage" => schedule P hK hv Tlow init

include hi in
theorem simultaneous {j : ℕ} (hj : j ≤ m) :
    prior (P := P) X j (stage j) ∧
    families.{u,v,w,z,a,b,z} P hK hv X j (stage j) ∧
    families.{u,v,w,z,a,b,k} P hK hv X j (stage j) := by
  induction j with
  | zero =>
    refine ⟨fun p hp he => (by omega : False).elim,?_,?_⟩ <;>
      intro l t hlt ι Z hgap p hp he <;> omega
  | succ j ih =>
    obtain ⟨h,hz,hk⟩ := ih (by omega)
    have hpos : 1 ≤ j+1 := Nat.succ_pos _
    have hs := (width_range P hK hv Tlow init j).2
    have hu := propagate_order (init (j+1)) (stage j) hpos hj hs h hz (hi _ hpos hj)
    refine ⟨?_,propagate_families _ _ hpos hj hs h hz hu,
      propagate_families _ _ hpos hj hs h hk hu⟩
    intro p hp hpj t
    rcases Nat.eq_or_lt_of_le hpj with he|he
    · subst p
      exact (hu t).trans (mul_le_mul_of_nonneg_right
        ((rates P (j+1) (init (j+1))).global_le (j+1) (stage j) η (span P hK hv)
        Tlow P.size.1) (X.Q_nonneg _))
    · exact (h p hp (Nat.le_of_lt_succ he) t).trans (mul_le_mul_of_nonneg_right
        (constant_increasing P hK hv Tlow init j) (X.Q_nonneg _))

include hi in
theorem scaled {j : ℕ} (hp : 1 ≤ j) (hj : j ≤ m) :
    X.sup j ≤ ENNReal.ofReal (stage j).C * X.Qₑ j := by
  have hh := (simultaneous.{u,v,w,z,a,b,0} P hK hv X init hi hj).1 j hp le_rfl
  rw [X.sup_eq hj]
  refine iSup_le fun t => (ENNReal.ofReal_le_ofReal (hh t)).trans_eq ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans (stage j).one_le),X.ofReal_Q hj]

include hi in
theorem original {j : ℕ} (hp : 1 ≤ j) (hj : j ≤ m) :
    (⨆ t : X.W.J, X.W.dev.H t j) ≤
      ENNReal.ofReal (((P.r hK hv)^j)⁻¹ * (stage j).C) * X.W.D.P j :=
  X.unscale (zero_le_one.trans (stage j).one_le) (scaled P hK hv X init hi hp hj)

include hi in
theorem all_families {j : ℕ} (hp : 1 ≤ j) (hj : j ≤ m) :
    ∀ {l t : X.W.J} {hlt : l < t} {ι : Type k} (Z : P.Registered hK hv X l t hlt ι),
      t.val - l.val ≤ span P hK hv * (stage j).τ →
        familySize Z j ≤ ENNReal.ofReal (stage j).C * X.Qₑ j :=
  fun Z hgap =>
    (simultaneous.{u,v,w,z,a,b,k} P hK hv X init hi hj).2.2 Z hgap j hp (Nat.lt_succ_self _)

end
end Curvature.Registration.Prefix.Induction
