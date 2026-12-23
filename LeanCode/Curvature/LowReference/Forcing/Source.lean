import Curvature.LowReference.Forcing.Membership
import Curvature.LowReference.Forcing.Triple

/-!
# The source quantity of the record in the labels

For `st:fd180-2:forcing`. The function `□U` of an entry `U = (B_l)_{αβ}` of the potential is the
trace of the covariant Hessian on the slab, read in the labels. The source quantity `Φ_F(S)` is the
square sum of the gradients of the eighteen independent functions `□U` in `L²(dV)`. So it bounds
the gradient of each one, a transposed or diagonal entry included, and it is at most their sum.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Fields

open Bel (ChartPoint)
open Framed (len len_nonneg)

variable {s : ℝ} (B : Fields s) {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Almost every point for `dV` lies in the closed slab. -/
theorem ae_mem_slab : ∀ᵐ z ∂B.dV, z ∈ slab s := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc) |>.mono
    fun z hz => ⟨hz,mem_univ _⟩

/-- The norm in `L²(dV)` is monotone in the lengths on the slab. -/
theorem bulk_mono_slab {U : ι → ChartPoint → ℝ} {V : κ → ChartPoint → ℝ}
    (h : ∀ z ∈ slab s, len U z ≤ len V z) : B.bulk U ≤ B.bulk V := by
  refine eLpNorm_mono_ae (B.ae_mem_slab.mono fun z hz => ?_)
  rw [Real.norm_of_nonneg (len_nonneg _ _),Real.norm_of_nonneg (len_nonneg _ _)]
  exact h z hz

/-- The norm of a double array is at most the sum of the norms of its parts. -/
theorem bulk_partial_le {V : ι × κ → ChartPoint → ℝ} (hV : ∀ a, ContDiffOn ℝ ∞ (V a) (slab s)) :
    B.bulk V ≤ ∑ j, B.bulk fun i => V (i,j) := by
  have hm (j : κ) : AEStronglyMeasurable (len fun i => V (i,j)) B.dV :=
    ((slab_aemeasurable (len_measurable (.of_continuous fun i => (hV (i,j)).continuousOn))).mono_ac
      (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
  refine (eLpNorm_mono (g := ∑ j, len fun i => V (i,j)) fun z => ?_).trans
    (eLpNorm_sum_le (fun j _ => hm j) one_le_two)
  rw [Finset.sum_apply,Real.norm_of_nonneg (len_nonneg _ _),Real.norm_eq_abs]
  exact (len_partial_le V z).trans (le_abs_self _)

end Curvature.Optical.Lapse.Fields

namespace Curvature.NormalRecord.Record

open Bel (ChartPoint)
open DivCurl (arrayNorm)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Strategy (Pair)
open Strategy.Slab (skew)

local notation "A₄" => 𝓡∂ 4

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- Every entry of a skew matrix is a multiple by `1`, `-1` or `0` of an independent one. -/
theorem skew_multiple (α β : Fin 4) : ∃ (c : ℝ) (q : Pair), |c| ≤ 1 ∧
    ∀ U : Pair → ℝ, skew U α β = c * U q := by
  rcases lt_trichotomy α β with h | rfl | h
  · exact ⟨1,⟨(α,β),h⟩,abs_one.le,fun U => by rw [skew,dif_pos h,one_mul]⟩
  · exact ⟨0,⟨(0,1),by decide⟩,abs_zero.trans_le zero_le_one,fun U => by simp [skew]⟩
  · exact ⟨-1,⟨(β,α),h⟩,by rw [abs_neg,abs_one],fun U => by
      rw [skew,dif_neg h.not_gt,dif_pos h,neg_one_mul]⟩

/-- The scalar entry `U = (B_l)_{αβ}` of the lowered potential on the slab, for every ordered pair
of indices. -/
def potentialEntry (l : Fin 3) (α β : Fin 4) (q : N.datum.R.S.M) : ℝ :=
  skew (fun a => N.B (l,a) q) α β

theorem potentialEntry_smooth (l : Fin 3) (α β : Fin 4) :
    SmoothScalar A₄ (N.potentialEntry l α β) := by
  obtain ⟨c,q,-,h⟩ := skew_multiple α β
  have he : N.potentialEntry l α β = fun y => c * N.B (l,q) y := funext fun y => h _
  rw [he]
  exact (SmoothScalar.constant c).mul (N.potential.smooth (l,q))

/-- The function `□U` for the entry `U = (B_l)_{αβ}`, in the original labels. -/
def waveEntry (l : Fin 3) (α β : Fin 4) : ChartPoint → ℝ :=
  N.datum.framed.box fun z => N.potentialMatrix l z α β

theorem waveEntry_smooth (l : Fin 3) (α β : Fin 4) :
    ContDiffOn ℝ ∞ (N.waveEntry l α β) (slab N.S) :=
  N.datum.framed.box_smooth (N.potentialMatrix_smooth l α β)

/-- The function is the wave operator of the slab, the trace of the covariant Hessian of `U`. -/
theorem waveEntry_box (l : Fin 3) (α β : Fin 4) {z : ChartPoint} (hz : z ∈ slab N.S) :
    N.waveEntry l α β z = N.datum.R.S.setting.box (N.potentialEntry l α β) (N.product z) :=
  N.datum.R.S.framed_box N.datum.R.label (N.potentialEntry_smooth l α β) (fun _ _ => rfl) hz

/-- The splitting `T²U = ΔU + ∑ a_i e_i U - □U` holds up to both caps. -/
theorem waveEntry_splitting (l : Fin 3) (α β : Fin 4) (z : ChartPoint) :
    let U : ChartPoint → ℝ := fun z => N.potentialMatrix l z α β
    N.datum.framed.dT (N.datum.framed.dT U) z = N.datum.framed.lap U z +
      ∑ i, N.datum.framed.a i z * N.datum.framed.ds U i z - N.waveEntry l α β z := by
  intro U
  rw [waveEntry,Framed.box,Framed.spatialWave]
  ring

/-- The source quantity at the final time is the norm of the array of the gradients. -/
theorem source_bulk : N.datum.R.Φ N.length.1 le_rfl none =
    N.datum.framed.bulk fun a : Fin 3 × (Fin 3 × Pair) =>
      N.datum.framed.ds (N.waveEntry a.2.1 a.2.2.val.1 a.2.2.val.2) a.1 :=
  (N.potential.source_total N.length.1 le_rfl).trans (N.datum.R.S.framed_source N.datum.R.label
    N.potential.smooth fun a z _ => N.potentialMatrix_pair a.1 a.2 z).symm

/-- The gradient of every function `□U` is at most the source quantity. -/
theorem wave_bulk_le (l : Fin 3) (α β : Fin 4) :
    N.datum.framed.bulk (N.datum.framed.ds (N.waveEntry l α β)) ≤
      N.datum.R.Φ N.length.1 le_rfl none := by
  obtain ⟨c,q,hc,h⟩ := skew_multiple α β
  have hs := N.potentialMatrix_smooth l q.val.1 q.val.2
  have hu : ∀ y ∈ slab N.S, N.potentialMatrix l y α β =
      c * N.potentialMatrix l y q.val.1 q.val.2 := fun y _ => by
    rw [N.potentialMatrix_pair]
    exact h fun q => N.B (l,q) (N.product y)
  have hb : ∀ y ∈ slab N.S, N.waveEntry l α β y = c * N.waveEntry l q.val.1 q.val.2 y :=
    fun y hy => N.datum.framed.box_scale hs hu hy
  rw [N.source_bulk]
  refine (Fields.bulk_mono_slab _ fun z hz => ?_).trans (N.datum.framed.bulk_reindex
    (φ := fun i : Fin 3 => (i,(l,q))) (fun _ _ h => (Prod.mk.inj h).1) _)
  refine ((congrArg arrayNorm (funext fun i => N.datum.framed.ds_scale (N.waveEntry_smooth l _ _)
    hb hz i)).trans (arrayNorm_smul c fun i =>
      N.datum.framed.ds (N.waveEntry l q.val.1 q.val.2) i z)).trans_le ?_
  exact mul_le_of_le_one_left (Framed.len_nonneg _ _) hc

/-- The source quantity is at most the sum over the eighteen independent entries. -/
theorem source_le_sum : N.datum.R.Φ N.length.1 le_rfl none ≤ ∑ a : Fin 3 × Pair,
    N.datum.framed.bulk (N.datum.framed.ds (N.waveEntry a.1 a.2.val.1 a.2.val.2)) := by
  rw [N.source_bulk]
  exact Fields.bulk_partial_le _ (V := fun a : Fin 3 × (Fin 3 × Pair) =>
    N.datum.framed.ds (N.waveEntry a.2.1 a.2.2.val.1 a.2.2.val.2) a.1) fun a =>
      N.datum.framed.ds_smooth (N.waveEntry_smooth _ _ _) a.1

/-- The provisional bound `Φ_F(S) ≤ Mm²`. -/
theorem source_size : N.datum.R.Φ N.length.1 le_rfl none ≤ ENNReal.ofReal (μ.M * N.q.m ^ 2) :=
  (N.source_le N.length.1 le_rfl).2.2.trans_eq (congrArg ENNReal.ofReal (by
    rw [(μ.numbers_eq N.scale).1]
    ring))

end Curvature.NormalRecord.Record
