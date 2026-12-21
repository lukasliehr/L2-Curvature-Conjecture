import Curvature.Wave.Projection

/-!
# Optional frequency projection on the full Sobolev scale

Lemma 18.25. A single parameter selects either the identity or the
same frequency cutoff at every order, including physical L².

See `st:a3-linear-wave:support-independent`.
-/

open Filter MeasureTheory
noncomputable section

namespace Curvature.Wave

abbrev Cutoff := Option ℕ

namespace Cutoff
open Sobolev

variable {d q : ℕ} {s : ℝ} (P : Cutoff)

def H (P : Cutoff) (s : ℝ) {d q : ℕ} : Wave.H d q s →L[ℝ] Wave.H d q s :=
  match P with
  | none => ContinuousLinearMap.id ℝ _
  | some N => project N s

def L (P : Cutoff) {d q : ℕ} : Wave.L d q →L[ℝ] Wave.L d q :=
  match P with
  | none => ContinuousLinearMap.id ℝ _
  | some N => projection N

theorem H_norm (u : Wave.H d q s) : ‖P.H s u‖ ≤ ‖u‖ := by
  cases P with
  | none => exact le_rfl
  | some N => exact project_norm N u

theorem L_norm (u : Wave.L d q) : ‖P.L u‖ ≤ ‖u‖ := by
  cases P with
  | none => exact le_rfl
  | some N => exact projection_norm N u

theorem selfAdjoint : IsSelfAdjoint (P.L (d := d) (q := q)) := by
  cases P with
  | none => exact LinearMap.IsSymmetric.isSelfAdjoint (fun _ _ => rfl)
  | some N => exact projection_selfAdjoint N

theorem physical (hs : 0 ≤ s) (u : Wave.H d q s) :
    Hs.realPhysical hs (P.H s u) = P.L (Hs.realPhysical hs u) := by
  cases P with
  | none => rfl
  | some N => exact project_physical N hs u

theorem value_eq (u : Wave.H d q 1) : value (P.H 1 u) = P.L (value u) :=
  P.physical zero_le_one u

theorem weakD_eq (j : Fin d) (u : Wave.H d q 1) :
    weakD j (P.H 1 u) = P.L (weakD j u) := by
  cases P with
  | none => rfl
  | some N => exact weakD_project N j u

theorem weak_partial {α : MultiIndex d} {u v : Wave.L d q}
    (hd : HasWeakPartial ⊤ α u v) : HasWeakPartial ⊤ α (P.L u) (P.L v) := by
  cases P with
  | none => exact hd
  | some N => exact projection_partial N hd

end Cutoff
end Curvature.Wave
