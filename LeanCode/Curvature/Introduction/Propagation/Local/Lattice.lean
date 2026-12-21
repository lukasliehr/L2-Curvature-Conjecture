import Curvature.Introduction.FiniteOrders
import Curvature.Harmonic.Volume
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Lattice classes in the asymptotically flat end

For Lemma 1.27 (`st:fe001-1:local`), at every truncation radius
select the integer centres in the admissible annulus. Congruence
modulo eight gives a fixed number of classes with disjoint enlarged
balls. The centres need not belong to the same chart for different
truncation radii.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Propagation
open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
local notation "L" => 𝓡∂ 4
local notation "E₄" => 𝓡 4

abbrev Lattice := Fin 3 → ℤ
abbrev Color := Fin 3 → Fin 8

def center (m : Lattice) : X := WithLp.toLp 2 fun i => (m i : ℝ)
def nearest (x : X) : Lattice := fun i => ⌊x i + 1/2⌋
def color (m : Lattice) : Color := fun i => ⟨(m i % 8).toNat,by omega⟩

theorem color_card : Fintype.card Color = 8^3 := by simp [Color]

theorem near (x : X) : x ∈ ball (center (nearest x)) 1 := by
  have hh (i : Fin 3) : (x - center (nearest x)) i ^ 2 ≤ (1/2:ℝ)^2 := by
    change (x i - (⌊x i+1/2⌋:ℤ))^2 ≤ _
    have hl := Int.floor_le (x i + 1/2)
    have hu := Int.sub_one_lt_floor (x i + 1/2)
    apply sq_le_sq'
    · linarith
    · linarith
  rw [mem_ball,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans_lt ?_
  norm_num

theorem separated {m n : Lattice} (hc : color m = color n) (hne : m ≠ n) :
    8 ≤ dist (center m) (center n) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have he : (m i % 8).toNat = (n i % 8).toNat := congrArg Fin.val (congrFun hc i)
  have hl : (8:ℤ) ≤ |m i - n i| := by
    rcases le_total (m i) (n i) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      omega
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le (center m - center n) i)
  change 8 ≤ ‖(m i:ℝ) - (n i:ℝ)‖
  rw [Real.norm_eq_abs]
  exact_mod_cast hl

theorem disjoint_balls {m n : Lattice} (hc : color m = color n) (hne : m ≠ n) :
    Disjoint (ball (center m) 3) (ball (center n) 3) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hd := dist_triangle (center m) x (center n)
  rw [dist_comm (center m) x] at hd
  linarith only [hd,mem_ball.mp hx,mem_ball.mp hy,separated hc hne]

theorem centers_finite (r : ℝ) (N : ℕ) :
    {m : Lattice | r+8 < ‖center m‖ ∧ ‖center m‖ < (N:ℝ)+2}.Finite := by
  have hh := Set.Finite.pi (t := fun _ : Fin 3 => Icc (-((N:ℤ)+2)) ((N:ℤ)+2))
    (fun _ => Set.finite_Icc _ _)
  apply hh.subset
  intro m hm i _
  have hx : |(m i:ℝ)| ≤ (N:ℝ)+2 :=
    (show ‖center m i‖ ≤ ‖center m‖ from PiLp.norm_apply_le _ _).trans hm.2.le
  exact_mod_cast abs_le.mp hx

def centers (r : ℝ) (N : ℕ) : Finset Lattice := (centers_finite r N).toFinset

theorem mem_centers {r : ℝ} {N : ℕ} {m : Lattice} :
    m ∈ centers r N ↔ r+8 < ‖center m‖ ∧ ‖center m‖ < (N:ℝ)+2 :=
  Set.Finite.mem_toFinset _

theorem covers {r : ℝ} {N : ℕ} {x : X} (hx : r+10 < ‖x‖) (hu : ‖x‖ ≤ (N:ℝ)) :
    ∃ m ∈ centers r N, x ∈ ball (center m) 1 := by
  refine ⟨nearest x,mem_centers.mpr ?_,near x⟩
  have hh := mem_ball.mp (near x)
  have hl := abs_le.mp (abs_norm_sub_norm_le x (center (nearest x)))
  rw [← dist_eq_norm] at hl
  constructor <;> linarith

end Curvature.Propagation
