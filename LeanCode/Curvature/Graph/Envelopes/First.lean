import Curvature.Graph.Envelopes.Higher
import Curvature.Graph.Envelopes.Mean

/-!
# First-jet control from the filled initial slice

The weight exponent may approach one. At the first jet retain
its weighted sixth norm and its unweighted square norm separately.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Envelopes

open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (maximum maximum_nonneg maximum_continuous)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Labels (larger extended)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {β : ℝ} {j : ℕ}

def factor (Z : Plan L Λ M) := Strip.width Z * (1+Z.c.C)

theorem factor_nonneg (Z : Plan L Λ M) : 0 ≤ factor Z :=
  mul_nonneg (Strip.positive Z).le (by linarith [Z.c.C_ge])

def firstCost (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) :=
  ballCost Z B 1 + (ENNReal.ofReal (Z.c.jet B 1) +
    ((ENNReal.ofReal (sliceCost Z B 1) + ENNReal.ofReal Z.c.S) +
      ENNReal.ofReal (factor Z) * upper Z B β 2))

def cost (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (j : ℕ) :=
  if j = 1 then firstCost Z B β else upper Z B β j

theorem firstCost_finite (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) : firstCost Z B β < ⊤ := by
  have hb := ballCost_finite Z B 1
  have hh := upper_finite Z B β 2
  unfold firstCost
  finiteness

theorem cost_finite (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (j : ℕ) : cost Z B β j < ⊤ := by
  rw [cost]
  split
  · exact firstCost_finite ..
  · exact upper_finite ..

variable [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    {A : Type*} {P : Input L A Λ M B} (O : Output Z P) (α : A)

theorem initial_values (x : X) :
    initial O α x = ‖Einstein.Filled.Ordered.array 1 (endField O α) 0 x‖ := by
  rw [initial,packed,ambient_jet (end_smooth O α) _ (by
    constructor <;> linarith [Z.c.positive])]

theorem initial_two :
    eLpNorm (initial O α) 2 (larger Z.selection none).μ ≤ ENNReal.ofReal (sliceCost Z B 1) := by
  have he : initial O α = fun x => ‖Einstein.Filled.Ordered.array 1 (endField O α) 0 x‖ :=
    funext (initial_values O α)
  rw [he,eLpNorm_norm]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (packet_slice O α le_rfl ⟨neg_nonpos.mpr Z.c.positive.le,Z.c.positive.le⟩)

theorem initial_six (hβ : β ∈ Ico (0:ℝ) 1) :
    let U := larger Z.selection none
    eLpNorm (U.weighted β (initial O α)) 6 U.μ ≤ ENNReal.ofReal Z.c.S := by
  intro U
  have ht : (0:ℝ) ∈ Icc (-Z.c.aW) Z.c.aW :=
    ⟨neg_nonpos.mpr Z.c.positive.le,Z.c.positive.le⟩
  have hm := le_add_self.trans (packet_weighted O α ht)
  refine (eLpNorm_mono_measure _ (show U.μ ≤ volume from Measure.restrict_le_self)).trans
    ((eLpNorm_mono ?_).trans hm)
  intro x
  change ‖Weighted.weight x ^ β • initial O α x‖ ≤ ‖Weighted.weight x •
    Einstein.Filled.Ordered.array 1 (endField O α) 0 x‖
  rw [initial_values,norm_smul,norm_smul,norm_norm,
    Real.norm_of_nonneg (Real.rpow_nonneg (Weighted.weight_pos _).le _),
    Real.norm_of_nonneg (Weighted.weight_pos _).le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (Weighted.weight_ge_one x) hβ.2.le).trans_eq
      (Real.rpow_one _)) (norm_nonneg _)

theorem first_control (hβ : β ∈ Ico (0:ℝ) 1) :
    Control (larger Z.selection none) β (maximum O α none 1) (firstCost Z B β) := by
  let U := larger Z.selection none
  let f := maximum O α none 1
  let g := maximum O α none 2
  let b := initial O α + factor Z • g
  have hbg (x) : 0 ≤ f x ∧ f x ≤ b x := ⟨maximum_nonneg O α none 1 x,first_le O α x⟩
  have hb : ∀ x, ‖f x‖ ≤ ‖b x‖ := fun x => by
    rw [Real.norm_of_nonneg (hbg x).1,Real.norm_of_nonneg ((hbg x).1.trans (hbg x).2)]
    exact (hbg x).2
  have hc := (upper_bound O α none hβ (le_refl 2)).2
  have hg : Continuous g := maximum_continuous O α none 2
  have hs : Continuous (initial O α) := initial_continuous O α
  refine ⟨firstCost_finite ..,?_,?_,?_⟩
  · refine .of_forall fun x => ?_
    rw [← ofReal_norm,Real.norm_of_nonneg (maximum_nonneg O α none 1 x)]
    exact (ENNReal.ofReal_le_ofReal (Strip.maximum_le O α none (le_refl 1) x)).trans
      (le_self_add.trans le_add_self)
  · refine (eLpNorm_mono hb).trans ((eLpNorm_add_le hs.aestronglyMeasurable
      (hg.const_smul (factor Z)).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_)
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (factor_nonneg Z)]
    exact (add_le_add ((initial_two O α).trans le_self_add)
      (mul_le_mul_right hc.two _)).trans (le_add_self.trans le_add_self)
  · have hm (x : X) : ‖U.weighted β f x‖ ≤ ‖U.weighted β b x‖ := by
      rw [Spaces.Patch.weighted,Spaces.Patch.weighted,norm_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
    have he : U.weighted β b = U.weighted β (initial O α) + factor Z • U.weighted β g := by
      funext x
      simp only [b,Spaces.Patch.weighted,Pi.add_apply,Pi.smul_apply,smul_add]
      rw [smul_comm (U.w x ^ β)]
    refine (eLpNorm_mono hm).trans ?_
    rw [he]
    refine (eLpNorm_add_le (weighted_measurable U hs β)
      ((weighted_measurable U hg β).const_smul (factor Z)) (by norm_num : (1:ℝ≥0∞) ≤ 6)).trans ?_
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (factor_nonneg Z)]
    exact (add_le_add ((initial_six O α hβ).trans le_add_self)
      (mul_le_mul_right hc.six _)).trans (le_add_self.trans le_add_self)

theorem control (i : Strip.Index Z) (hβ : β ∈ Ico (0:ℝ) 1) (hj : 1 ≤ j) :
    Control (larger Z.selection i) β (maximum O α i j) (cost Z B β j) := by
  rw [cost]
  split
  · rename_i h
    subst j
    cases i with
    | none => exact first_control O α hβ
    | some b =>
      obtain ⟨h₂,htop⟩ := ball_control O α b β (le_refl 1)
      exact Control.of_weighted (firstCost_finite ..) (fun x _ => Labels.weight_one Z.selection (some b) x)
        hβ.1 (h₂.trans le_self_add) (htop.mono fun _ hx => hx.trans le_self_add)
  · exact (upper_bound O α i hβ (show 2 ≤ j by omega)).2

end Curvature.Graph.Envelopes
