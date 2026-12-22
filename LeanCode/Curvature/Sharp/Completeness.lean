import Curvature.Sharp.SquareSum
import Curvature.Sharp.Frame.Density
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Reconstruction of summable block families

Lemma `st:sharp-a:completeness`. Summability in the Bochner space
gives absolute pointwise summability almost everywhere, including
the infinity exponent. The common negative-order realization
identifies the sum without choosing an inverse Fourier representative.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs Complexified)

variable {T : ℝ} {q : ℝ≥0∞} [hq : Fact (1 ≤ q)]

private theorem reconstructLp {V W : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    [NormedAddCommGroup W] (J : V →+ W) (hc : Continuous J)
    (u : ℕ → ℝ → V) (w : ℝ → W)
    (hm : ∀ j, AEStronglyMeasurable (u j) (time T))
    (hs : ∀ t, HasSum (fun j => J (u j t)) (w t)) {D : ℝ≥0∞}
    (he : D = ∑' j, eLpNorm (u j) q (time T)) (hd : D < ⊤) :
    ∃ (F : ℕ → Lp V q (time T)) (g : Lp V q (time T)),
      (∀ j, ⇑(F j) =ᵐ[time T] u j) ∧ Summable (fun j => ‖F j‖) ∧ HasSum F g ∧
      ‖g‖ₑ ≤ D ∧ ∀ᵐ t ∂time T, Summable (fun j => ‖u j t‖) ∧
        HasSum (fun j => u j t) (g t) ∧ J (g t) = w t := by
  rw [he] at hd ⊢
  have hp (j : ℕ) : MemLp (u j) q (time T) := ⟨hm j,(ENNReal.le_tsum j).trans_lt hd⟩
  let F (j : ℕ) := (hp j).toLp (u j)
  have he' : ∑' j, ‖F j‖ₑ = ∑' j, eLpNorm (u j) q (time T) :=
    tsum_congr fun j => Lp.enorm_toLp (hp j)
  have hF := (he'.trans_lt hd).ne
  refine ⟨F,∑' j, F j,fun j => (hp j).coeFn_toLp,tsum_enorm_ne_top_iff_summable_norm.mp hF,
    (Summable.of_enorm hF).hasSum,enorm_tsum_le_tsum_enorm.trans_eq he',?_⟩
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hq.out hm hd.ne,
    Lp.hasSum_coeFn_tsum hF,ae_all_iff.mpr fun j => (hp j).coeFn_toLp] with t ht hu hv
  have h : HasSum (fun j => u j t) (⇑(∑' j, F j) t) := by
    exact hu.congr_fun (fun j => (hv j).symm)
  exact ⟨ht,h,(h.map J hc).unique (hs t)⟩

omit [Fact (1 ≤ q)] in
theorem time_sup {V : Type*} [NormedAddCommGroup V] {u : ℝ → V}
    (hT : 0 < T) (hu : ContinuousOn u (Icc 0 T)) :
    eLpNorm u ⊤ (time T) = ⨆ t ∈ Icc 0 T, ‖u t‖ₑ := by
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  exact Frame.time_essSup hT hu.enorm

variable (C : Cutoff) {E : Type*} [NormedAddCommGroup E]

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem reconstruct (h : D T E) (hd : besov C q 0 1 h < ⊤) :
    ∃ (F : ℕ → Lp (L2Class 2 E) q (time T)) (g : Lp (L2Class 2 E) q (time T)),
      (∀ j, ⇑(F j) =ᵐ[time T] fun t => block C j (h t)) ∧
      Summable (fun j => ‖F j‖) ∧ HasSum F g ∧ ‖g‖ₑ ≤ besov C q 0 1 h ∧
      ∀ᵐ t ∂time T, Summable (fun j => ‖block C j (h t)‖) ∧
        HasSum (fun j => block C j (h t)) (g t) ∧ l2 E (g t) = h t :=
  reconstructLp (l2 E).toLinearMap.toAddMonoidHom (l2 E).continuous
    (fun j t => block C j (h t)) h
    (fun j => (block_stronglyMeasurable C j h).aestronglyMeasurable)
    (fun t => l2_block_hasSum C (h t)) (besov_zero_one C q h) hd

theorem project_sup {u : ℝ → L2Class 2 E} (hT : 0 < T) (hu : ContinuousOn u (Icc 0 T))
    (j : ℕ) : eLpNorm (fun t => project C j (u t)) ⊤ (time T) =
      ⨆ t ∈ Icc 0 T, ‖project C j (u t)‖ₑ :=
  time_sup hT ((project C j).continuous.comp_continuousOn hu)

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem realL2_block_hasSum (f : Hs.realSpace (-2) 2 E) :
    HasSum (fun j => realL2 E (realBlock C j f)) f := by
  have he (j) : realL2 E (realBlock C j f) = realInOrder C j f := by
    apply Subtype.ext
    change l2 (Complexified E) (Sobolev.embedL2 (realBlock C j f)) = inOrder C j f.val
    rw [embed_realBlock,l2_block]
  simp only [he]
  exact realInOrder_hasSum C f

theorem realReconstruct (h : RealD T E) (hd : realBesov C q 0 1 h < ⊤) :
    ∃ (F : ℕ → Lp (L2Class 2 E) q (time T)) (g : Lp (L2Class 2 E) q (time T)),
      (∀ j, ⇑(F j) =ᵐ[time T] fun t => realBlock C j (h t)) ∧
      Summable (fun j => ‖F j‖) ∧ HasSum F g ∧ ‖g‖ₑ ≤ realBesov C q 0 1 h ∧
      ∀ᵐ t ∂time T, Summable (fun j => ‖realBlock C j (h t)‖) ∧
        HasSum (fun j => realBlock C j (h t)) (g t) ∧ realL2 E (g t) = h t := by
  refine reconstructLp (realL2 E).toLinearMap.toAddMonoidHom (realL2 E).continuous
    (fun j t => realBlock C j (h t)) h
    (fun j => (realBlock_integrable C j h).aestronglyMeasurable)
    (fun t => realL2_block_hasSum C (h t)) ?_ hd
  simp only [realBesov,besov_zero_one,blockSize_embedD]

theorem realProject_sup {u : ℝ → L2Class 2 E} (hT : 0 < T) (hu : ContinuousOn u (Icc 0 T))
    (j : ℕ) : eLpNorm (fun t => realProject C j (u t)) ⊤ (time T) =
      ⨆ t ∈ Icc 0 T, ‖realProject C j (u t)‖ₑ :=
  time_sup hT ((realProject C j).continuous.comp_continuousOn hu)

end Real
end Curvature.Sharp
