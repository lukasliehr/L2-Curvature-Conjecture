import Curvature.Exterior.ScaledPhase

/-!
# Families of physical rays on the buffered annulus

Lemma 70.28 (`st:fd094-2:physical-rays`). The space and sphere parameters
specify the position at the upper time and momentum at the lower time,
respectively. Both derivative relations use the same family on the
closed interval.
-/

open Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Exterior.PhysicalRays

open Angular (Sphere Space)
open ScaledPhase (D B M)

abbrev Family := ℝ × Space × Sphere → Space

local notation "T" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {Λ R R₀ S s L ε : ℝ}

structure Rays (d : ScaledPhase Λ R R₀ S) (s L ε : ℝ) (X P : Family) : Prop where
  smoothX : ContMDiffOn T 𝓘(ℝ,Space) ∞ X (Icc 0 s ×ˢ B ×ˢ univ)
  smoothP : ContMDiffOn T 𝓘(ℝ,Space) ∞ P (Icc 0 s ×ˢ B ×ˢ univ)
  terminal : ∀ Y ∈ B, ∀ w, X (s,Y,w) = Y
  initial : ∀ Y ∈ B, ∀ w : Sphere, P (0,Y,w) = w.val
  radius : ∀ Y ∈ B, ∀ w, R₀ < R * ‖X (0,Y,w)‖
  physical : ∀ v ∈ Icc 0 s, ∀ Y ∈ B, ∀ w, P (v,Y,w) = d.p v (X (v,Y,w)) w
  position : ∀ v ∈ Icc 0 s, ∀ Y ∈ B, ∀ w, X (v,Y,w) ∈ D
  increment : ∀ v ∈ Icc 0 s, ∀ Y ∈ B, ∀ w : Sphere, ‖P (v,Y,w) - w.val‖ ≤ L*ε*v
  shell : ∀ v ∈ Icc 0 s, ∀ Y ∈ B, ∀ w, 3/4 ≤ ‖P (v,Y,w)‖ ∧ ‖P (v,Y,w)‖ ≤ 5/4
  evolution : ∀ v ∈ Icc 0 s, ∀ Y ∈ B, ∀ w,
    HasDerivWithinAt (fun t => X (t,Y,w)) (d.V v (X (v,Y,w)) (P (v,Y,w))) (Icc 0 s) v ∧
    HasDerivWithinAt (fun t => P (t,Y,w)) (d.W v (X (v,Y,w)) (P (v,Y,w))) (Icc 0 s) v

variable {d : ScaledPhase Λ R R₀ S} {X P : Family}

theorem Rays.in_M (h : Rays d s L ε X P) {v : ℝ} (hv : v ∈ Icc 0 s)
    {Y : Space} (hY : Y ∈ B) (w : Sphere) : P (v,Y,w) ∈ M :=
  ⟨lt_of_lt_of_le (by norm_num) (h.shell v hv Y hY w).1,
    lt_of_le_of_lt (h.shell v hv Y hY w).2 (by norm_num)⟩

theorem Rays.terminal_q (h : Rays d s L ε X P) (hs : s ∈ d.J)
    {Y : Space} (hY : Y ∈ B) (w : Sphere) :
    d.q s Y w = P (s,Y,w) - P (0,Y,w) := by
  rw [h.physical s (right_mem_Icc.mpr hs.1) Y hY w,h.terminal Y hY w,h.initial Y hY w]
  rfl

end Curvature.Exterior.PhysicalRays
