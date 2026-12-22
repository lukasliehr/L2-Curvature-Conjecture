import Curvature.Optical.Massive.Data.Blocks

/-!
# Measurability of included tensor fields

Joint Lebesgue measurability in the full moving list is equivalent
to joint Lebesgue measurability of every ambient tensor in fixed
coordinates. The change of frame uses the metric and frame alone.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Family

open Sharp (X)
open Sharp.Frame (Leaf ListSpace basis Word)
open Sharp.Interface (Lebesgue measure)
open Heat.Parameter (Time completed Lists)
open Hodge (intervalMeasure)

variable {s C₀ h η : ℝ} (F : Family C₀ h η s)

theorem entries_iff {a b : ℕ} (u : Sharp.Interface.Field s a b) :
    AEStronglyMeasurable (Sharp.Interface.entries F.leaf u) (measure s) ↔ Lebesgue u := by
  let e (z : Time s × X) := (F.leaf z.1).e z.2
  constructor
  · intro hm
    have h₁ (i j) : Measurable (fun z => Tensor.transition (e z) basis i j) :=
      ((basis.dualBasis i).toContinuousLinearMap.continuous.comp (F.joint.frame j)).measurable
    have h₂ (i j) : Measurable (fun z => Tensor.transition basis (e z) i j) := by
      have hh : (fun z => Tensor.transition basis (e z) i j) =
          fun z => (F.leaf z.1).P.g z.2 (basis j) (e z i) :=
        funext fun z => (F.leaf z.1).dual z.2 i (basis j)
      rw [hh]
      exact ((F.joint.metric.clm_apply continuous_const).clm_apply (F.joint.frame i)).measurable
    have ha (k : Word a) (l : Word b) :
        AEMeasurable (fun z => Tensor.components (e z) a b (u z) (k,l)) (measure s) := by
      have hh := ((PiLp.continuous_apply 2 _ (Fin.append k l)).comp_aestronglyMeasurable hm)
      simpa only [Function.comp_def,Sharp.Interface.entries,Sharp.Frame.components_append,e]
        using hh.aemeasurable
    rintro ⟨i,j⟩
    simp_rw [fun z => Tensor.components_transition (e z) basis (u z) i j]
    refine AEMeasurable.nullMeasurable ?_
    exact Finset.aemeasurable_fun_sum _ fun k _ => Finset.aemeasurable_fun_sum _ fun l _ =>
      ((Finset.measurable_fun_prod _ fun t _ => h₁ (i t) (k t)).mul
        (Finset.measurable_fun_prod _ fun t _ => h₂ (l t) (j t))).aemeasurable.mul (ha k l)
  · intro hu
    obtain ⟨v,hv,he⟩ := Sharp.Interface.borel_version hu
    have hh := (Sharp.Bands.continuous_fields F.joint).measurable_entries hv
    exact hh.aestronglyMeasurable.congr (he.symm.mono fun z hz =>
      congrArg (Sharp.Frame.components (e z) a b) hz)

variable {ι : Type*} [Fintype ι] {p b : ι → ℕ}

theorem measurable_iff (G : Time s × X → Full p b) :
    AEStronglyMeasurable (F.entries G) ((intervalMeasure s).prod volume) ↔
      ∀ i, Lebesgue (fun z => G z i) := by
  constructor
  · intro hG i
    exact (F.entries_iff (fun z => G z i)).mp
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hG)
  · intro hG
    let V := fun i => ListSpace (p i + b i)
    have hh : AEMeasurable (fun z => (F.entries G z).ofLp) (measure s) :=
      aemeasurable_pi_lambda _ fun i =>
        ((F.entries_iff (fun z => G z i)).mpr (hG i)).aemeasurable
    exact (PiLp.continuous_toLp 2 V).comp_aestronglyMeasurable hh.aestronglyMeasurable

theorem productNorm_eq (C : Sharp.Cutoff) (R : F.Bundle p b) (G : Time s × X → Full p b)
    (hG : F.Valid R .two (F.entries G)) :
    F.productNorm C R G = Xq C .two (F.entries G) := if_pos hG.2

end Curvature.Optical.Massive.Family
