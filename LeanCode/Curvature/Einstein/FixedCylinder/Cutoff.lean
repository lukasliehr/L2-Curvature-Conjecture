import Curvature.Einstein.CanonicalSlab.State.Raw
import Curvature.Measure.TestConvolution
import Curvature.WaveAtlas.CutoffEstimates.Extension

/-!
# Sobolev bounds for the fixed spatial cutoff

Step 1 of `st:a16-harmonic-overlap:model`. For each multi-index take
the L² norm of a finite sum of absolute derivatives of the cutoff.
This controls the product by the ordered coordinate bounds on the ball,
including the case of zero amplitude. The extra derivative of the
metric is taken before collecting the weak derivatives.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.FixedCylinder

open CanonicalSlab (inputSize)
open ConstraintFields (Field Patch)
open Extension.Ball.Density (D₁ eLpNorm_gradient_le_sum)
open Iteration (Domain)
open Iteration.Commutator (smooth_jet jet_linear jet_space)
open Mixed (derivs subindices unitIndex)
open Sobolev (axis)
open Weighted (MemSobolev Index JetIndex degree)

namespace Cutoff

variable {χ : Domain → ℝ} {f : Field} {A : ℝ} {p : ℕ}

private theorem mixed (hf : ContDiffOn ℝ ∞ f (ball 0 2))
    (hb : ∀ i : ℕ, i ≤ p+1 → ∀ (w : Fin i → Fin 3) (x : Domain), x ∈ ball 0 2 →
      ‖iteratedFDeriv ℝ i f x (fun j => axis (w j))‖ ≤ A)
    {β : Index} (hβ : degree β ≤ p+1) {x : Domain} (hx : x ∈ ball 0 2) :
    ‖derivs axis β f x‖ ≤ A := by
  have hl := (Sobolev.coordinateDirections_perm (Mixed.word β)).length_eq
  rw [List.length_map,Mixed.multiplicity_word,Sobolev.coordinateDirections_length] at hl
  have he := Sobolev.directional_eq_iteratedFDeriv isOpen_ball
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (p+1)))
    (hl.trans_le hβ) (axis ∘ (Mixed.word β).get) hx
  rw [← List.map_ofFn,List.ofFn_get] at he
  rw [derivs,he]
  exact hb _ (hl.trans_le hβ) _ _ hx

private def majorant (χ : Domain → ℝ) (α : Index) (x : Domain) :=
  ∑ β ∈ subindices α, (Mixed.binomial α β : ℝ) * ‖derivs axis (α-β) χ x‖

private def cost (χ : Domain → ℝ) (α : Index) :=
  (eLpNorm (majorant χ α) 2 volume).toReal

private theorem product (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ ball 0 2)
    (ha : 0 ≤ A) (hf : ContDiffOn ℝ ∞ f (ball 0 2))
    (hb : ∀ i : ℕ, i ≤ p+1 → ∀ (w : Fin i → Fin 3) (x : Domain), x ∈ ball 0 2 →
      ‖iteratedFDeriv ℝ i f x (fun j => axis (w j))‖ ≤ A) :
    ContDiff ℝ ∞ (χ • f) ∧ ∀ α : Index, degree α ≤ p+1 →
      eLpNorm (derivs axis α (χ • f)) 2 volume ≤ ENNReal.ofReal (cost χ α * A) := by
  refine ⟨WaveAtlas.CutoffEstimates.smooth (V := ⟨ball 0 2,isOpen_ball⟩) hc hs hf,
    fun α hα => ?_⟩
  have hk : HasCompactSupport χ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans ball_subset_closedBall)
  have hm : MemLp (majorant χ α) 2 volume := by
    refine memLp_finsetSum _ fun β _ => ?_
    have hd : MemLp (derivs axis (α-β) χ) 2 volume :=
      (smooth_jet hc _).continuous.memLp_of_hasCompactSupport
        (Sobolev.compact_directional hc hk _)
    exact hd.norm.const_mul _
  refine le_trans (b := eLpNorm (A • majorant χ α) 2 volume) (eLpNorm_mono fun x => ?_) ?_
  · by_cases hx : x ∈ ball (0:Domain) 2
    · have h₁ := hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (p+1))
      have h₂ := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (p+1))
      change ‖derivs axis α (fun y => χ y • f y) x‖ ≤ _
      rw [CoordinateProducts.leibniz isOpen_ball h₁.contDiffOn h₂ hα hx,
        Pi.smul_apply,norm_smul,Real.norm_of_nonneg ha,mul_comm]
      refine (norm_sum_le _ _).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right (Real.le_norm_self _) ha))
      rw [majorant,Finset.sum_mul]
      refine Finset.sum_le_sum fun β hβ => norm_nsmul_le.trans ?_
      rw [norm_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mixed hf hb ((CoordinateProducts.order_le (Mixed.mem_subindices.mp hβ)).trans hα) hx)
        (norm_nonneg _)) (Nat.cast_nonneg _)
    have he : χ • f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))] with y hy
      rw [Pi.smul_apply',hy,Pi.zero_apply,zero_smul]
    have hz : derivs axis α (χ • f) x = 0 := by
      by_cases h : α = 0
      · rw [h,Mixed.derivs_zero,he.eq_of_nhds]
      exact EndWaves.Truncation.jet_const he h
    rw [hz,norm_zero]
    exact norm_nonneg _
  · rw [eLpNorm_const_smul,Real.enorm_of_nonneg ha,cost,mul_comm _ A,
      ENNReal.ofReal_mul ha,ENNReal.ofReal_toReal hm.2.ne]

private theorem gradient (hf : ContDiff ℝ ∞ f) (α : Index) :
    eLpNorm (derivs axis α (D₁ f)) 2 volume ≤
      ∑ i : Fin 3, eLpNorm (derivs axis (α + unitIndex i) f) 2 volume := by
  have hd : ContDiff ℝ ∞ (D₁ f) := contDiffOn_univ.mp
    (Weighted.ExteriorCutoff.D₁_smooth (Ω := ⊤) hf.contDiffOn)
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Mat 3)
  refine (eLpNorm_gradient_le_sum (by norm_num) (fun i =>
    ((P i).continuous.comp (smooth_jet hd α).continuous).aestronglyMeasurable)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  change eLpNorm (P i ∘ derivs axis α (D₁ f)) _ _ ≤ _
  rw [← jet_linear hd,← jet_space hf]
  exact le_rfl

end Cutoff

open Cutoff (cost product)

theorem cutoff_estimate {χ : Domain → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ ball (0:Domain) 2) :
    ∃ L : ℕ → ℝ, (∀ p, 0 ≤ L p) ∧ ∀ (p : ℕ) (A : ℝ), 0 ≤ A →
      ∀ h k : Field, Patch (ball (0:Domain) 2) h k →
      (∀ i : ℕ, i ≤ p+1 → ∀ (w : Fin i → Fin 3) (x : Domain), x ∈ ball (0:Domain) 2 →
        ‖iteratedFDeriv ℝ i (fun y => h y - 1) x (fun j => axis (w j))‖ ≤ A ∧
        ‖iteratedFDeriv ℝ i k x (fun j => axis (w j))‖ ≤ A) →
      let h' := fun x => 1 + χ x • (h x - 1)
      let k' := fun x => χ x • k x
      MemSobolev ⊤ p (D₁ h') ∧ MemSobolev ⊤ p k' ∧ inputSize p h' k' ≤ L p * A := by
  let C := fun α : Index => ∑ i : Fin 3, cost χ (α + unitIndex i)
  have hcost (α) : 0 ≤ cost χ α := ENNReal.toReal_nonneg
  have hC (α) : 0 ≤ C α := Finset.sum_nonneg fun _ _ => hcost _
  refine ⟨fun p => (∑ α : JetIndex p, C α.val) + ∑ α : JetIndex p, cost χ α.val,
    fun p => add_nonneg (Finset.sum_nonneg fun _ _ => hC _)
      (Finset.sum_nonneg fun _ _ => hcost _),fun p A ha h k hp hb => ?_⟩
  obtain ⟨hh,bh⟩ := product (p := p) (f := h-1) hc hs ha (hp.smooth_metric.sub contDiffOn_const)
    (fun i hi w x hx => (hb i hi w x hx).1)
  obtain ⟨hk,bk⟩ := product (p := p) hc hs ha hp.smooth_second
    (fun i hi w x hx => (hb i hi w x hx).2)
  have hd : ContDiff ℝ ∞ (D₁ (χ • (h-1))) := contDiffOn_univ.mp
    (Weighted.ExteriorCutoff.D₁_smooth (Ω := ⊤) hh.contDiffOn)
  have h₁ := CanonicalSlab.State.collect (r := p) hd ha (fun α => C α.val)
    (fun _ => hC _) (fun α => (Cutoff.gradient hh α.val).trans (by
      unfold C
      rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => mul_nonneg (hcost _) ha)]
      refine Finset.sum_le_sum fun i _ => bh _ ?_
      rw [Weighted.degree_step]
      exact Nat.succ_le_succ (Weighted.mem_indices.mp α.property)))
  have h₂ := CanonicalSlab.State.collect (r := p) hk ha (fun α => cost χ α.val)
    (fun _ => hcost _)
    (fun α => bk _ ((Weighted.mem_indices.mp α.property).trans (Nat.le_succ p)))
  change MemSobolev ⊤ p (D₁ (1 + χ • (h-1))) ∧ MemSobolev ⊤ p (χ • k) ∧
    inputSize p (1 + χ • (h-1)) (χ • k) ≤ _
  rw [inputSize,← Harmonic.Finish.D₁_sub_one (1 + χ • (h-1)),add_sub_cancel_left,add_mul]
  exact ⟨h₁.1,h₂.1,add_le_add h₁.2 h₂.2⟩

end Curvature.Einstein.FixedCylinder
