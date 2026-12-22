import Curvature.Initial.HorizontalCalculus.Multiplier

/-!
# Products of the metric and inverse metric entries

A contraction plan can only use a bounded number of links. Each
link has a multiplier bound, including the Kronecker symbols and
the cases with empty slot sets.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Leaf (pairing)
open ForcedStrip.Leaf.Layout (Plan link variance indices)

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)
variable {r t u v a b : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 3/2)

include h hρ

theorem pair_weight (i j : Slot r t) :
    Mult (fun y => pairing (g (F.X w (s,y))) i j) ρ (C^(r+t)) := by
  let L (n : Fin r) := IncomingMultipliers.embed (fun y => g (F.X w (s,y)) (i.1 n) (j.1 n))
  let R (n : Fin t) := IncomingMultipliers.embed
    (fun y => (g (F.X w (s,y)))⁻¹ (i.2 n) (j.2 n))
  have hl := Mult.prod Finset.univ (m := L)
    (fun n => Mult.of_coeff (h.lower (i.1 n) (j.1 n)) hρ)
  have hr := Mult.prod Finset.univ (m := R)
    (fun n => Mult.of_coeff (h.upper (i.2 n) (j.2 n)) hρ)
  rw [pow_add]
  simpa only [pairing,ForcedStrip.Norms.matrix_apply,Complex.ofReal_mul,Complex.ofReal_prod,
    Finset.card_univ,Fintype.card_fin,L,R,IncomingMultipliers.embed,Pi.mul_def] using! hl.mul hr

theorem link_weight (p q : Bool) (i j : Fin 3) :
    Mult (fun y => (link (g (F.X w (s,y))) p q i j : ℂ)) ρ C := by
  have he : Mult (fun _ => ((if i = j then 1 else 0 : ℝ) : ℂ)) ρ C := by
    by_cases h' : i = j
    · simp only [if_pos h',Complex.ofReal_one]
      exact (Mult.one _).enlarge h.one
    simp only [if_neg h',Complex.ofReal_zero]
    exact (Mult.zero _).enlarge (zero_le_one.trans h.one)
  cases p <;> cases q
  · exact Mult.of_coeff (h.upper i j) hρ
  · exact he
  · exact he
  · exact Mult.of_coeff (h.lower i j) hρ

omit h hρ in
theorem links (D : Plan r t u v a b) : D.n ≤ r+t+(u+v)+(a+b) := by
  have h := Fintype.card_congr D.paired
  simp only [ForcedStrip.Leaf.Layout.Inputs,ForcedStrip.Leaf.Layout.Positions,
    Fintype.card_sum,Fintype.card_fin] at h
  omega

theorem plan_weight (D : Plan r t u v a b) (i : Slot r t) (j : Slot u v) (k : Slot a b) :
    Mult (fun y => (D.weight (g (F.X w (s,y))) i j k : ℂ)) ρ (C^(r+t+(u+v)+(a+b))) := by
  simp only [Plan.weight,Complex.ofReal_prod]
  apply Mult.enlarge (Mult.prod Finset.univ (fun _ => link_weight h hρ _ _ _ _))
  rw [Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ h.one (links D)

end Curvature.Initial.HorizontalCalculus
