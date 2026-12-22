import Curvature.Connection.Equations.Bracket
import Curvature.Connection.Equations.PotentialEquation

/-!
# Expansion of the current

Lemma `st:connection:J-lemma`. The product rule for a matrix bracket and
linearity in each slot expand the divergence of the commutator form. The
Cartan formula expands the contraction with the curvature. Every connection
correction is a multiple of a connection matrix, so the remaining terms are
one cubic matrix.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

namespace FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The cubic part of the current. -/
def cubic (ν : Fin 4) : Matrix (Fin 4) (Fin 4) B :=
  (2 : ℝ) • ∑ μ, sign μ • ⁅E.A μ, ∑ l, E.A μ l ν • E.A l⁆ -
    ∑ μ, sign μ • ⁅E.A μ, ∑ l, E.A ν l μ • E.A l⁆ - ∑ μ, sign μ • ⁅E.A μ, ⁅E.A μ, E.A ν⁆⁆

theorem Q_ddivM : E.Q = E.ddivM E.A :=
  Matrix.ext fun u v => (E.Q_apply u v).trans (E.ddivM_apply _ u v).symm

theorem dtwoM_W (ν : Fin 4) : E.dtwoM E.W ν = ⁅E.Q, E.A ν⁆ +
    ∑ μ, sign μ • ⁅E.A μ, matD (E.D μ) (E.A ν) - ∑ l, E.A μ l ν • E.A l⁆ := by
  rw [Q_ddivM, ddivM, dtwoM, Bracket.sum_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Bracket.real_left, ← smul_add]
  refine congrArg (sign μ • ·) ?_
  simp only [W, matD_lie, Bracket.sub_left, Bracket.sub_right, Bracket.sum_left, Bracket.sum_right,
    Bracket.smul_left, Bracket.smul_right]
  abel

/-- The expansion of the current into brackets of connection matrices. -/
theorem J_expansion (ν : Fin 4) : E.J ν = -⁅E.Q, E.A ν⁆ -
    (2 : ℝ) • ∑ μ, sign μ • ⁅E.A μ, matD (E.D μ) (E.A ν)⁆ +
    ∑ μ, sign μ • ⁅E.A μ, matD (E.D ν) (E.A μ)⁆ + E.cubic ν := by
  have h1 : ∑ μ, sign μ • ⁅E.A μ, matD (E.D μ) (E.A ν) - ∑ l, E.A μ l ν • E.A l⁆ =
      (∑ μ, sign μ • ⁅E.A μ, matD (E.D μ) (E.A ν)⁆) -
        ∑ μ, sign μ • ⁅E.A μ, ∑ l, E.A μ l ν • E.A l⁆ := by
    simp only [Bracket.sub_right, smul_sub, Finset.sum_sub_distrib]
  have h2 : E.contraction ν = (∑ μ, sign μ • ⁅E.A μ, matD (E.D μ) (E.A ν)⁆) -
      (∑ μ, sign μ • ⁅E.A μ, matD (E.D ν) (E.A μ)⁆) -
      ((∑ μ, sign μ • ⁅E.A μ, ∑ l, E.A μ l ν • E.A l⁆) -
        ∑ μ, sign μ • ⁅E.A μ, ∑ l, E.A ν l μ • E.A l⁆) +
      ∑ μ, sign μ • ⁅E.A μ, ⁅E.A μ, E.A ν⁆⁆ := by
    simp only [contraction, F, cartanForm, sub_smul, Finset.sum_sub_distrib, Bracket.add_right,
      Bracket.sub_right, smul_add, smul_sub, Finset.sum_add_distrib]
  rw [J, dtwoM_W, h1, h2, cubic]
  module

end FrameAlgebra

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The cubic matrix in the current. -/
def cubic (ν : Fin 4) (p : M) : Mat :=
  (2 : ℝ) • ∑ μ, comm (C.raisedA μ p) (∑ l, C.A μ p l ν • C.A l p) -
    ∑ μ, comm (C.raisedA μ p) (∑ l, C.A ν p l μ • C.A l p) -
    ∑ μ, comm (C.raisedA μ p) (comm (C.A μ p) (C.A ν p))

theorem evm_cubic (ν : Fin 4) (p : M) : evm I p (C.algebra.cubic ν) = C.cubic ν p := by
  simp only [FrameAlgebra.cubic, cubic, C.raised_comm, frame_ev]
  rfl

/-- The divergence of the commutator form. -/
theorem divergence_W (ν : Fin 4) (p : M) : C.divTwoMatrix C.Wform ν p =
    comm (C.Q p) (C.A ν p) + ∑ μ, comm (C.raisedA μ p)
      (matrix (D I (C.e μ)) (C.A ν) p - ∑ l, C.A μ p l ν • C.A l p) := by
  have h := congrArg (evm I p) (C.algebra.dtwoM_W ν)
  rw [← C.evm_dtwo (W := C.Wform) (w := C.algebra.W) fun i j q => (C.evm_W i j q).symm] at h
  simp only [C.raised_comm]
  simp only [frame_ev] at h
  exact h

/-- The expansion of the current. -/
theorem current_expansion (ν : Fin 4) (p : M) : C.Jform p (C.e ν p) =
    -comm (C.Q p) (C.A ν p) -
      (2 : ℝ) • ∑ μ, comm (C.raisedA μ p) (matrix (D I (C.e μ)) (C.A ν) p) +
      ∑ μ, comm (C.raisedA μ p) (matrix (D I (C.e ν)) (C.A μ) p) + C.cubic ν p := by
  have h := congrArg (evm I p) (C.algebra.J_expansion ν)
  simp only [C.evm_J, C.evm_cubic, frame_ev] at h
  simp only [C.Jform_frame, C.raised_comm]
  exact h

end Setting
end Curvature.Connection
