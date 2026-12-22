import Curvature.Initial.SelectedExchange.Basic
import Curvature.FIO.Coercivity

/-!
# The annular rows of the exchanged seed

For `st:active-inverse:selected:main`, swapping the inputs
leaves the first row unchanged and negates the second row.
The identity is proved first on the smooth representatives,
then on the actual pair of L² classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.SelectedExchange
open Parabolic.Graph (Field)
open Inversion (Seed Sign Data p q c)
open Optical.NormalData (plus minus signs signed_plus signed_minus)
open FIO
open FIO.Coercivity (Hypotheses spatial velocity)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open Inversion (Inputs Dstar position physicalRow positionClass initial)

variable {g h : Field} {u : Seed} {R₀ τ : ℝ} (D : Data g h u R₀)

theorem M_swap (σ : Sign) (a : Dstar) :
    Inversion.M (seed D) σ a = Inversion.M D (swap σ) a := by
  rw [Inversion.M_apply,Inversion.M_apply,phase]

theorem Q_swap (σ : Sign) (a : Dstar) :
    Inversion.Q (seed D) σ a = Inversion.Q D (swap σ) a := by
  rw [Inversion.Q_apply,Inversion.Q_apply,phase,speed]

theorem Qbar_swap (σ : Sign) (a : Dstar) :
    Inversion.Qbar (seed D) σ a = Inversion.Qbar D (swap σ) a := by
  rw [Inversion.Qbar_apply,Inversion.Qbar_apply,phase,speed]

theorem position_swap (a : Inputs) : position (seed D) a = position D a.swap := by
  rw [Inversion.position_formula,Inversion.position_formula,M_swap,M_swap,swap_plus,
    swap_minus,add_comm]
  rfl

theorem physical_swap (a : Inputs) : physicalRow (seed D) a = -physicalRow D a.swap := by
  rw [Inversion.physical_formula,Inversion.physical_formula,Q_swap,Q_swap,swap_plus,
    swap_minus,neg_sub]
  rfl

theorem class_swap (a : Inputs) : positionClass (seed D) a = positionClass D a.swap := by
  refine Inversion.Classes.unique (Inversion.position_ae (seed D) a) ?_
  rw [position_swap]
  exact Inversion.position_ae D a.swap

theorem initial_swap (a : Inputs) :
    (initial (seed D) a).1 = (initial D a.swap).1 ∧
    (initial (seed D) a).2.val = -(initial D a.swap).2.val := by
  refine ⟨?_,physical_swap D a⟩
  rw [(Inversion.initial_formula (seed D) a).1,(Inversion.initial_formula D a.swap).1,class_swap]

def reflect (y : FIO.G) : FIO.G := WithLp.toLp 2 ![y 0,-y 1]

theorem row_swap {D : Data g h u (3/2)} {d : Branch.Data}
    (H : Hypotheses D d τ) (a : Inputs) :
    (transfer H).A (Weights.base a) = reflect (H.A (Weights.base a.swap)) := by
  have ha := H.realizes a.swap
  have hb := (transfer H).realizes a
  obtain ⟨hp,hq⟩ := initial_swap D a
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hb.1.trans (hp.trans ha.1.symm)
  change (transfer H).A (Weights.base a) 1 = -(H.A (Weights.base a.swap) 1)
  apply Lp.ext
  refine hb.2.trans ?_
  rw [hq]
  exact ha.2.symm.neg.trans (Lp.coeFn_neg _).symm

end Curvature.Initial.SelectedExchange
