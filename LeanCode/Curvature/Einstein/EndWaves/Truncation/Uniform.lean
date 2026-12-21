import Curvature.Einstein.State.Commutator.Calculus
import Curvature.Einstein.WeakJets
import Curvature.Extension.Ball.Density.Approximation

/-!
# Uniform square-integrability of the spatial jets

For `st:fe001-1:waves` quantify over the outer radius only after
choosing the bound. The numerical size is the multi-index square
sum of the actual weak derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.EndWaves

open Weighted (MemSobolev Index JetIndex degree unweightedNorm)
open Iteration.Commutator (smooth_jet jet_linear)
open Sobolev (axis)
open Mixed (derivs)

variable {s : ℝ} {p : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def UniformL2 (s : ℝ) (u : ℝ → SpatialVector → E) : Prop :=
  ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ R, s+3+20 < R → eLpNorm (u R) 2 volume ≤ B

variable [NormedSpace ℝ E] [NormedSpace ℝ F]
    {u : ℝ → SpatialVector → E} {v : ℝ → SpatialVector → F}

theorem UniformL2.linear (hu : UniformL2 s u) (L : E →L[ℝ] F) :
    UniformL2 s (fun R => L ∘ u R) := by
  obtain ⟨B,hB,h⟩ := hu
  refine ⟨‖L‖ₑ * B,ENNReal.mul_lt_top (by finiteness) hB,fun R hr => ?_⟩
  apply le_trans (b := eLpNorm (‖L‖ • u R) 2 volume)
  · apply eLpNorm_mono
    intro x
    simp only [Function.comp_apply,Pi.smul_apply,norm_smul,norm_norm]
    exact L.le_opNorm _
  rw [eLpNorm_const_smul,enorm_norm]
  exact mul_le_mul_right (h R hr) _

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem UniformL2.congr (hu : UniformL2 s u)
    (he : ∀ R, s+3+20 < R → ∀ x, ‖v R x‖ = ‖u R x‖) : UniformL2 s v := by
  obtain ⟨B,hB,h⟩ := hu
  exact ⟨B,hB,fun R hr => (eLpNorm_mono (fun x => (he R hr x).le)).trans (h R hr)⟩

def Controlled (s : ℝ) (p : ℕ) (u : ℝ → SpatialVector → E) : Prop :=
  (∀ R, s+3+20 < R → ContDiff ℝ ∞ (u R)) ∧
  ∀ α : Index, degree α ≤ p → UniformL2 s (fun R => derivs axis α (u R))

theorem Controlled.linear (hu : Controlled s p u) (L : E →L[ℝ] F) :
    Controlled s p (fun R => L ∘ u R) := by
  refine ⟨fun R hr => L.contDiff.comp (hu.1 R hr),fun α hα =>
    ((hu.2 α hα).linear L).congr (fun R hr x => ?_)⟩
  rw [jet_linear (hu.1 R hr)]

theorem Controlled.sobolev [FiniteDimensional ℝ E] (hu : Controlled s p u) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ R, s+3+20 < R →
      MemSobolev ⊤ p (u R) ∧ Iteration.size p (u R) ≤ B := by
  choose C hC h using fun α : JetIndex p => hu.2 α.val (Weighted.mem_indices.mp α.property)
  let A := ∑ α, C α ^ 2
  have ha : A < ⊤ := ENNReal.sum_lt_top.mpr fun α _ => ENNReal.pow_lt_top (hC α)
  refine ⟨max 1 (Real.sqrt A.toReal),le_max_left _ _,fun R hr => ?_⟩
  have hs : ContDiffOn ℝ p (u R) (⊤ : Weighted.Region) :=
    ((hu.1 R hr).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl p)).contDiffOn
  have hn : unweightedNorm ⊤ p (u R) ^ 2 ≤ A := by
    rw [(weak_jets hs).2.2.2]
    refine Finset.sum_le_sum fun α _ => pow_le_pow_left₀ zero_le ?_ _
    rw [← Mixed.derivs_axis,Weighted.vol_top]
    exact h α R hr
  have hf : unweightedNorm ⊤ p (u R) < ⊤ := by
    simpa only [ENNReal.pow_lt_top_iff,OfNat.ofNat_ne_zero,or_false] using hn.trans_lt ha
  refine ⟨⟨(weak_jets hs).1,hf⟩,le_trans ?_ (le_max_right _ _)⟩
  apply Real.le_sqrt_of_sq_le
  rw [Iteration.size,← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono ha.ne hn

theorem Controlled.gradient {f : ℝ → SpatialVector → Sobolev.Gradient 3 E}
    (hs : ∀ R, s+3+20 < R → ContDiff ℝ ∞ (f R))
    (h : ∀ i, Controlled s p (fun R x => f R x i)) : Controlled s p f := by
  refine ⟨hs,fun α hα => ?_⟩
  choose B hB hb using fun i => (h i).2 α hα
  refine ⟨∑ i, B i,ENNReal.sum_lt_top.mpr fun i _ => hB i,fun R hr => ?_⟩
  have hj := (smooth_jet (hs R hr) α).continuous
  apply (Extension.Ball.Density.eLpNorm_gradient_le_sum (by norm_num)
    (fun i => (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => E) i).continuous.comp hj)).aestronglyMeasurable)).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hb i R hr
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => E) i
  change eLpNorm (derivs axis α (L ∘ f R)) 2 volume ≤ _ at hi
  rw [jet_linear (hs R hr)] at hi
  exact hi

end Curvature.Einstein.EndWaves
