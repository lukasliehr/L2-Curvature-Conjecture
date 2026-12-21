import Curvature.Einstein.EndWaves.Truncation.Cutoff
import Curvature.Einstein.EndWaves.Truncation.Uniform
import Curvature.Calculus.CoordinateProducts.Leibniz
import Curvature.Weighted.ExteriorCutoff.Product
import Curvature.Weighted.WeakCalculus.Product

/-!
# Cutting off an array given on an exterior

Step 1 of `st:fe001-1:waves`. The two cases use the same product
estimate. For a derivative of the metric deviation the only term
allowed to lack an unweighted square integral is its zeroth jet.
In that case a positive derivative has landed on the cutoff.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.EndWaves.Truncation

open Weighted (MemSobolev Index JetIndex degree weight weight_pos exterior vol)
open Sobolev (axis)
open Mixed (derivs subindices unitIndex)
open Extension.Ball.Density (D₁)

variable {s R : ℝ} {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpatialVector → E} {α β : Index}

def truncate (s : ℝ) (f : SpatialVector → E) (R : ℝ) : SpatialVector → E :=
  fun x => cutoff s R x • f x

theorem near_zero (hs : 1 < s) (hR : s+3+20 < R) (f : SpatialVector → E)
    {x : SpatialVector} (hx : x ∉ exterior (s+1)) :
    truncate s f R =ᶠ[𝓝 x] fun _ => 0 := by
  have hx' : ‖x‖ < s+2 := (le_of_not_gt hx).trans_lt (by linarith)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx')] with y hy
  rw [truncate,cutoff_zero hs hR (le_of_lt hy),zero_smul]

theorem smooth (hs : 1 < s) (hR : s+3+20 < R)
    (hf : ContDiffOn ℝ ∞ f (exterior (s+1))) : ContDiff ℝ ∞ (truncate s f R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ exterior (s+1)
  · exact (cutoff_smooth hs R).contDiffAt.smul
      (hf.contDiffAt ((exterior (s+1)).isOpen.mem_nhds hx))
  exact contDiffAt_const.congr_of_eventuallyEq (near_zero hs hR f hx)

private theorem term (hs : 1 < s) (α β : Index)
    (hm : MemLp (derivs axis β f) 2 (vol (exterior (s+1))) ∨
      β = 0 ∧ α ≠ 0 ∧ MemLp (fun x => (weight x)⁻¹ • f x) 2 (vol (exterior (s+1)))) :
    ∃ B : SpatialVector → ℝ, MemLp B 2 (vol (exterior (s+1))) ∧
      ∀ R, s+3+20 < R → ∀ x, ‖Mixed.binomial α β •
        (derivs axis (α-β) (cutoff s R) x • derivs axis β f x)‖ ≤ B x := by
  rcases hm with hm|⟨rfl,hα,hm⟩
  · obtain ⟨C,hC,h⟩ := derivative hs (α-β)
    refine ⟨_,(hm.norm.const_smul C).const_smul (Mixed.binomial α β : ℝ),
      fun R hr x => norm_nsmul_le.trans ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h R hr x)
      (norm_nonneg _)) (Nat.cast_nonneg _)
  · obtain ⟨C,hC,h⟩ := positive_derivative hs hα
    refine ⟨_,(hm.norm.const_smul C).const_smul (Mixed.binomial α 0 : ℝ),
      fun R hr x => norm_nsmul_le.trans ?_⟩
    have hh := h R hr x
    have hw := weight_pos x
    have hh' : ‖derivs axis α (cutoff s R) x‖ ≤ C * (weight x)⁻¹ := by
      rw [mul_comm C,le_inv_mul_iff₀ hw]
      exact hh
    simp only [Mixed.derivs_zero,Pi.smul_apply,smul_eq_mul,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    rw [← mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh' (norm_nonneg _))
      (Nat.cast_nonneg _)

theorem jet (hs : 1 < s) (hf : ContDiffOn ℝ ∞ f (exterior (s+1)))
    (hm : ∀ β ≤ α, MemLp (derivs axis β f) 2 (vol (exterior (s+1))) ∨
      β = 0 ∧ α ≠ 0 ∧ MemLp (fun x => (weight x)⁻¹ • f x) 2 (vol (exterior (s+1)))) :
    UniformL2 s (fun R => derivs axis α (truncate s f R)) := by
  classical
  let Ω := exterior (s+1)
  choose! B hB hb using fun β (hβ : β ∈ subindices α) =>
    term hs α β (hm β (Mixed.mem_subindices.mp hβ))
  let H := fun x => ∑ β ∈ subindices α, B β x
  have hH : MemLp H 2 (vol Ω) := memLp_finsetSum _ hB
  have hi := (memLp_indicator_iff_restrict Ω.isOpen.measurableSet).mpr hH
  refine ⟨_,hi.2,fun R hr => eLpNorm_mono fun x => ?_⟩
  change ‖derivs axis α (truncate s f R) x‖ ≤ ‖(Ω : Set SpatialVector).indicator H x‖
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
    have hc : ContDiffOn ℝ (degree α) (cutoff s R) Ω :=
      ((cutoff_smooth hs R).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
    have hu := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (degree α))
    unfold truncate
    rw [CoordinateProducts.leibniz Ω.isOpen hc hu (α := α) le_rfl hx]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun β hβ => hb β hβ R hr x)).trans
      (Real.le_norm_self _))
  have he := near_zero hs hr f hx
  by_cases h : α = 0
  · rw [h,Mixed.derivs_zero,he.eq_of_nhds,norm_zero]
    exact norm_nonneg _
  rw [jet_const he h,norm_zero]
  exact norm_nonneg _

variable [FiniteDimensional ℝ E] {Ω : Weighted.Region}

theorem mixed_mem (hf : ContDiffOn ℝ ∞ f Ω) (hm : MemSobolev Ω p f) (hα : degree α ≤ p) :
    MemLp (derivs axis α f) 2 (vol Ω) := by
  let a : JetIndex p := ⟨α,Weighted.mem_indices.mpr hα⟩
  have hj := (weak_jets (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl p))).2.1 a
  rw [Mixed.derivs_axis]
  exact ⟨hj.2.1.aestronglyMeasurable,
    (weak_jets (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl p))).2.2.1.mp hm a⟩

theorem controlled (hs : 1 < s) (hf : ContDiffOn ℝ ∞ f (exterior (s+1)))
    (hm : MemSobolev (exterior (s+1)) p f) : Controlled s p (truncate s f) := by
  refine ⟨fun _ hr => smooth hs hr hf,fun α hα => jet hs hf (fun β hβ => Or.inl ?_)⟩
  exact mixed_mem hf hm ((CoordinateProducts.order_le hβ).trans hα)

omit [FiniteDimensional ℝ E] in
private theorem jet_space (hf : ContDiffOn ℝ ∞ f Ω) (α : Index) (i : Fin 3) :
    EqOn (derivs axis α (fun x => D₁ f x i)) (derivs axis (α + unitIndex i) f) Ω := by
  induction α using Mixed.index_induction with
  | base =>
    intro x hx
    rw [Mixed.derivs_step axis hf Ω.isOpen _ _ hx,Mixed.derivs_zero,Mixed.derivs_zero]
    rfl
  | step α j ih =>
    intro x hx
    have hg : ContDiffOn ℝ ∞ (fun x => D₁ f x i) Ω :=
      (hf.fderiv_of_isOpen Ω.isOpen (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiffOn_const
    rw [Mixed.derivs_step axis hg Ω.isOpen _ _ hx,add_right_comm α (unitIndex j),
      Mixed.derivs_step axis hf Ω.isOpen _ _ hx,
      (ih.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)).fderiv_eq]

private theorem positive_mem (hf : ContDiffOn ℝ ∞ f Ω) (hm : MemSobolev Ω p (D₁ f))
    (hα : α ≠ 0) (ha : degree α ≤ p+1) : MemLp (derivs axis α f) 2 (vol Ω) := by
  induction α using Mixed.index_induction with
  | base => exact False.elim (hα rfl)
  | step α i _ =>
    rw [Weighted.degree_step] at ha
    letI := FiniteDimensional.complete ℝ E
    let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => E) i
    have he := mixed_mem (L.contDiff.comp_contDiffOn (Weighted.ExteriorCutoff.D₁_smooth hf))
      (hm.linear L) (Nat.le_of_succ_le_succ ha)
    refine he.ae_eq ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact jet_space hf α i hx

theorem controlled_gradient (hs : 1 < s) (hf : ContDiffOn ℝ ∞ f (exterior (s+1)))
    (hm : MemSobolev (exterior (s+1)) p (D₁ f))
    (h₀ : MemLp (fun x => (weight x)⁻¹ • f x) 2 (vol (exterior (s+1)))) :
    Controlled s p (fun R => D₁ (truncate s f R)) := by
  have hg (R) (hr : s+3+20 < R) := smooth hs hr hf
  have hd (R) (hr : s+3+20 < R) : ContDiff ℝ ∞ (D₁ (truncate s f R)) :=
    contDiffOn_univ.mp (Weighted.ExteriorCutoff.D₁_smooth
      (Ω := ⊤) (hg R hr).contDiffOn)
  apply Controlled.gradient hd
  intro i
  refine ⟨fun R hr => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => E) i).contDiff.comp
    (hd R hr),fun α hα => ?_⟩
  have hj : UniformL2 s (fun R => derivs axis (α+unitIndex i) (truncate s f R)) := by
    refine jet hs hf (fun β hβ => ?_)
    by_cases h : β = 0
    · exact Or.inr ⟨h,by intro he; have := congrArg degree he; simp at this,h₀⟩
    apply Or.inl
    apply positive_mem hf hm h
    exact (CoordinateProducts.order_le hβ).trans (by rw [CoordinateProducts.order_step]; exact Nat.succ_le_succ hα)
  exact hj.congr fun R hr x => congrArg norm
    (congrFun (Iteration.Commutator.jet_space (hg R hr) α i) x)

end Curvature.Einstein.EndWaves.Truncation
