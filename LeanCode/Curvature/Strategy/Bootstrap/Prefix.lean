import Curvature.Strategy.Bootstrap.Dual
import Curvature.Strategy.Restrict.Small

/-!
# Norms on a prefix

For `st:strategyoftheproof:bootstrap`. The mixed, spacetime and dual norms of an array on the
restriction of a slab to `[0,s]` are the norms of the original array over the times in `(0,s)`,
for the original measures. In particular the metric, the test class and the pairing at each
retained time are unchanged.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

theorem restrict_mixed {I : Set ℝ} (hI : MeasurableSet I) (hi : I ⊆ Icc 0 s) (p q : ℝ≥0∞)
    (f : S.M → ℝ) : (S.restrict h₀ hs).mixed I p q (f ∘ S.inc h₀ hs) = S.mixed I p q f :=
  eLpNorm_congr_ae ((ae_restrict_mem hI).mono fun _ hr => restrict_slice h₀ hs q f (hi hr))

theorem restrict_total {r : ℝ} (hr : r ≤ s) (f : S.M → ℝ) :
    (S.restrict h₀ hs).total r (f ∘ S.inc h₀ hs) = S.total r f := by
  have hm := (S.inc_measurable h₀ hs)
  have hp : MeasurePreserving (S.inc h₀ hs) ((S.restrict h₀ hs).dM.restrict
      ((S.restrict h₀ hs).cut r)) (S.dM.restrict (S.cut r)) := by
    have h := (S.inc_volume h₀ hs).restrict_preimage_emb hm (S.cut r)
    rw [Measure.restrict_restrict (S.cut_measurable r),show S.cut r ∩ S.cut s = S.cut r from
      inter_eq_left.mpr (preimage_mono (Icc_subset_Icc_right hr))] at h
    exact h
  rw [total,total,← hp.map_eq,hm.eLpNorm_map_measure]

variable {ι : Type*}

theorem leaf_test {r : (S.restrict h₀ hs).J} {Ψ : ι → S.Leaf (S.instant h₀ hs r) → ℝ} :
    (S.restrict h₀ hs).LeafTest r (fun a => Ψ a ∘ S.leaf h₀ hs r) ↔
      S.LeafTest (S.instant h₀ hs r) Ψ := by
  refine forall_congr' fun a => and_congr ⟨fun h => ?_,fun h => h.comp (S.leaf h₀ hs r).contMDiff⟩
    ⟨fun h => ?_,fun h => h.comp_homeomorph (S.leaf h₀ hs r).toHomeomorph⟩
  · exact (h.comp (S.leaf h₀ hs r).symm.contMDiff).congr fun z =>
      congrArg (Ψ a) ((S.leaf h₀ hs r).apply_symm_apply z).symm
  · refine (congrArg HasCompactSupport (funext fun z => ?_)).mp
      (h.comp_homeomorph (S.leaf h₀ hs r).symm.toHomeomorph)
    exact congrArg (Ψ a) ((S.leaf h₀ hs r).apply_symm_apply z)

variable [Fintype ι]

theorem leaf_testPairing (Z : ι → S.M → ℝ) (r : (S.restrict h₀ hs).J)
    (Ψ : ι → S.Leaf (S.instant h₀ hs r) → ℝ) :
    (S.restrict h₀ hs).testPairing (fun a => Z a ∘ S.inc h₀ hs) r (fun a => Ψ a ∘ S.leaf h₀ hs r) =
      S.testPairing Z (S.instant h₀ hs r) Ψ :=
  (S.leaf_volume h₀ hs r).integral_comp (S.leaf h₀ hs r).toHomeomorph.measurableEmbedding
    fun z => ∑ a, Z a z.val * Ψ a z

theorem leaf_testEnergy {r : (S.restrict h₀ hs).J} {Ψ : ι → S.Leaf (S.instant h₀ hs r) → ℝ}
    (h : S.LeafTest (S.instant h₀ hs r) Ψ) :
    (S.restrict h₀ hs).testEnergy r (fun a => Ψ a ∘ S.leaf h₀ hs r) =
      S.testEnergy (S.instant h₀ hs r) Ψ := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    ((S.leaf_volume h₀ hs r).integral_comp (S.leaf h₀ hs r).toHomeomorph.measurableEmbedding
      fun z => Green.covectorLength (S.h (S.instant h₀ hs r)) (mvfderiv S₃ (Ψ a)) z ^ 2)
  have hd : mvfderiv S₃ (Ψ a ∘ S.leaf h₀ hs r) =
      Green.pullCovector (S.leaf h₀ hs r) (mvfderiv S₃ (Ψ a)) :=
    funext fun z => Green.pull_differential _ ((h a).1.mdifferentiable (by simp)) z
  have hl := Green.pull_length (S.leaf h₀ hs r) ((S.restrict h₀ hs).riemannian r)
    (S.riemannian (S.instant h₀ hs r)) (S.leaf_metric h₀ hs r) (mvfderiv S₃ (Ψ a)) z
  exact congrArg (· ^ 2) ((congrArg (fun q => Green.covectorLength _ q z) hd).trans hl)

/-- The dual norm at a retained time is unchanged. -/
theorem restrict_dual (Z : ι → S.M → ℝ) (r : (S.restrict h₀ hs).J) :
    (S.restrict h₀ hs).dual (fun a => Z a ∘ S.inc h₀ hs) r = S.dual Z (S.instant h₀ hs r) := by
  have he : Function.Surjective fun (Ψ : ι → S.Leaf (S.instant h₀ hs r) → ℝ) (a : ι) =>
      Ψ a ∘ S.leaf h₀ hs r := fun Φ => ⟨fun a => Φ a ∘ (S.leaf h₀ hs r).symm,funext fun a =>
    funext fun z => congrArg (Φ a) ((S.leaf h₀ hs r).symm_apply_apply z)⟩
  refine (he.iSup_comp _).symm.trans (iSup_congr fun Ψ => ?_)
  refine iSup_congr_Prop (S.leaf_test h₀ hs) fun h => ?_
  have hE := S.leaf_testEnergy h₀ hs h
  exact iSup_congr_Prop (by rw [hE]) fun _ => by rw [S.leaf_testPairing h₀ hs]

theorem restrict_dualNorm (Z : ι → S.M → ℝ) {r : ℝ} (hr : r ≤ s) :
    (S.restrict h₀ hs).dualNorm (fun a => Z a ∘ S.inc h₀ hs) r = S.dualNorm Z r := by
  refine eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_)
  have hv' : v ∈ Icc 0 s := ⟨hv.1.le,hv.2.le.trans hr⟩
  exact ((S.restrict h₀ hs).dualAt_eq _ ⟨v,hv'⟩).trans
    ((S.restrict_dual h₀ hs Z ⟨v,hv'⟩).trans (S.dualAt_eq Z ⟨v,S.window h₀ hs hv'⟩).symm)

end Curvature.Strategy.Slab
