import Curvature.FIO.Gap.Supported

/-!
# Two bounds for forms with positive multipliers

Lemma `fio:gap`. The general normed-space estimate is `first`, and
`first_multiplier` and `second` apply on arbitrary complex L² spaces.
Here both estimates are also obtained on the spectral subspaces of
the original L² spaces, with the same constants.
-/

open MeasureTheory Set
noncomputable section

namespace Curvature.FIO.Gap

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {a A b B d : ℝ} {E : Set α} {F : Set β}
    (r : Multiplier μ a A) (s : Multiplier ν b B) {H : Form (supported μ E) (supported ν F)}

theorem first_supported (hd : 0 ≤ d)
    (h : ∀ f g, ‖L (r.compress E) (s.compress F) H f g‖ ≤ d * ‖f‖ * ‖g‖)
    (f : supported μ E) (g : supported ν F) : ‖H f g‖ ≤ d * ‖f‖ * ‖g‖ / (a+b) :=
  first (H := H) r.pos r.ordered s.pos s.ordered (r.compress_gap E) (s.compress_gap F) hd h f g

theorem second_supported (hd : 0 ≤ d)
    (h : ∀ f g, ‖L (r.compress E) (s.compress F) (L (r.compress E) (s.compress F) H) f g‖ ≤
      d * ‖r.compress E f‖ * ‖s.compress F g‖)
    (f : supported μ E) (g : supported ν F) : ‖H f g‖ ≤ d/4 * ‖f‖ * ‖g‖ :=
  twice (r.upper_pos.trans_le (le_max_left A B)) (r.compress_cayley E (le_max_left _ _))
    (s.compress_cayley F (le_max_right _ _)) (r.sqrt.inv.compress E) (s.sqrt.inv.compress F)
    (fun u => Subtype.ext (r.sqrt.inv_op u.val)) (fun v => Subtype.ext (s.sqrt.inv_op v.val))
    (fun u => Subtype.ext (r.op_inv_sqrt u.val)) (fun v => Subtype.ext (s.op_inv_sqrt v.val))
    (fun u => Subtype.ext (r.inv_sqrt_op u.val)) (fun v => Subtype.ext (s.inv_sqrt_op v.val))
    hd h f g

end Curvature.FIO.Gap
