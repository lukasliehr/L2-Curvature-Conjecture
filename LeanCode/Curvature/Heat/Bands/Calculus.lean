import Curvature.Heat.Bands.Resolution
import Curvature.Heat.SymbolCalculus.Basic

/-!
# Spectral bands on a form and its real fixed subspace

Self-adjointness, the order bounds and the strong sum are stated
in each coefficient field. The conjugation commutes with the same
cutoff on every complexified bundle.
-/

open Filter Set
open scoped InnerProductSpace ComplexOrder Topology
noncomputable section

namespace Curvature.Heat.Bands.Cutoff

attribute [local instance] InnerProductSpace.complexToReal

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (C : Cutoff) (F : ClosedForm H V)

private theorem inner_complex {g : Symbol} (h : g ∈ Icc (0:Symbol) 1) (x : H) :
    ⟪x,F.op g x⟫_ℂ ∈ Icc 0 (↑(‖x‖^2 : ℝ) : ℂ) := by
  refine ⟨F.op_nonneg h.1 x,(F.op_mono h.2 x).trans_eq ?_⟩
  rw [map_one]
  change ⟪x,x⟫_ℂ = _
  simp

theorem complex_order (j : ℕ) :
    IsSelfAdjoint (C.project F.op j) ∧ IsSelfAdjoint (C.enlarge F.op j) ∧
    ∀ x : H, ⟪x,C.project F.op j x⟫_ℂ ∈ Icc 0 (↑(‖x‖^2 : ℝ) : ℂ) ∧
      ⟪x,C.enlarge F.op j x⟫_ℂ ∈ Icc 0 (↑(‖x‖^2 : ℝ) : ℂ) :=
  ⟨F.op_selfAdjoint _,F.op_selfAdjoint _,fun x =>
    ⟨inner_complex F (C.band_range j) x,inner_complex F (C.wide_range j) x⟩⟩

theorem complex_sum (x : H) :
    HasSum (fun j => C.project F.op j x) x ∧
      Tendsto (fun J => C.partialSum F.op J x) atTop (𝓝 x) :=
  ⟨C.band_hasSum F.op F.norm_op_le (by rw [F.op_coord]; exact F.resolvent_dense) x,
    C.partial_tendsto F.op F.norm_op_le (by rw [F.op_coord]; exact F.resolvent_dense) x⟩

variable {F} (A : ClosedForm.Conjugation F)

theorem conjugation (j : ℕ) (x : H) :
    A.ambient.J (C.project F.op j x) = C.project F.op j (A.ambient.J x) ∧
    A.ambient.J (C.enlarge F.op j x) = C.enlarge F.op j (A.ambient.J x) :=
  ⟨A.op_comm _ _,A.op_comm _ _⟩

private theorem inner_real {g : Symbol} (h : g ∈ Icc (0:Symbol) 1) (x : A.ambient.fixed) :
    ⟪x,A.op g x⟫_ℝ ∈ Icc 0 (‖x‖^2) := by
  refine ⟨A.op_nonneg h.1 x,(A.op_mono h.2 x).trans_eq ?_⟩
  rw [map_one]
  change ⟪x,x⟫_ℝ = _
  exact real_inner_self_eq_norm_sq _

theorem real_order (j : ℕ) :
    IsSelfAdjoint (C.project A.op j) ∧ IsSelfAdjoint (C.enlarge A.op j) ∧
    ∀ x : A.ambient.fixed, ⟪x,C.project A.op j x⟫_ℝ ∈ Icc 0 (‖x‖^2) ∧
      ⟪x,C.enlarge A.op j x⟫_ℝ ∈ Icc 0 (‖x‖^2) :=
  ⟨A.op_selfAdjoint _,A.op_selfAdjoint _,fun x =>
    ⟨inner_real A (C.band_range j) x,inner_real A (C.wide_range j) x⟩⟩

theorem real_sum (x : A.ambient.fixed) :
    HasSum (fun j => C.project A.op j x) x ∧
      Tendsto (fun J => C.partialSum A.op J x) atTop (𝓝 x) :=
  ⟨C.band_hasSum A.op A.norm_op_le (by rw [A.op_coord]; exact A.resolvent_dense) x,
    C.partial_tendsto A.op A.norm_op_le (by rw [A.op_coord]; exact A.resolvent_dense) x⟩

end Curvature.Heat.Bands.Cutoff
