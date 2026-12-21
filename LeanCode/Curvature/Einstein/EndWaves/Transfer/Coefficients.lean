import Curvature.Einstein.EndWaves.Transfer.Window

/-!
# Uniform coefficient control from the H² cap

Only the state and the metric values are used to control the coefficient
derivatives of Lemma 27.40. The spatial derivatives of the state are not
assumed bounded.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator BoundedContinuousFunction
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer.Window

open Sobolev (axis Hs)
open Iteration (Domain Order size BCPath)
open Iteration.Energy (maps partialCost cost Coefficients differential_le norm_sign signed_derivative)
open Reduction (State E Op)

variable {Λ L T t σ : ℝ} {g : X → Sym 4} (h : Window Λ L T g)
local notation "I" => Icc (-T) T

include h

theorem state_mem (ht : t ∈ I) : Weighted.MemSobolev ⊤ 2 (stateRow g t) := by
  apply Iteration.memSobolev_of_l2_jets (h.state_smooth ht)
  intro α
  exact (Lp.memLp _).ae_eq
    (Iteration.Graph.represents α.property (h.state_smooth ht) (h.represents t ht))

theorem state_bc : BCPath I 1 (stateRow g) := by
  let R := Hs.representativeMap (d := 3) (E := State) (s := (↑(2:ℕ) : ℝ)) (by norm_num)
  refine ⟨R ∘ h.lift,R.contDiff.comp_contDiffOn h.regular,fun s hs => ?_⟩
  exact (Continuous.ae_eq_iff_eq volume (R _).continuous (h.state_smooth hs).continuous).mp
    ((Hs.realRepresentative_ae (by norm_num) _ _).trans (h.represents s hs))

theorem state_bound (ht : t ∈ I) (x) : ‖stateRow g t x‖ ≤ Weighted.C₂.toReal * L := by
  obtain ⟨u,_,hu⟩ := h.state_bc
  have he := (h.state_mem ht).bounded_norm (u := u t) (EventuallyEq.of_eq (hu t ht))
  rw [← congrFun (hu t ht) x]
  exact ((u t).norm_coe_le_norm x).trans
    (he.trans (mul_le_mul_of_nonneg_left (h.bound t ht) ENNReal.toReal_nonneg))

theorem metric_bc : BCPath I 0 (metricRow g) := by
  obtain ⟨C,hC⟩ := (Reduction.region_compact (Filled.region h.elliptic)).exists_bound_of_continuousOn
    (continuousOn_id (α := E))
  let a (s : ℝ) : Domain →ᵇ E := if hs : s ∈ I then
    BoundedContinuousFunction.ofNormedAddCommGroup (metricRow g s) (h.metric_smooth hs).continuous
      C (fun x => hC _ (h.values_at hs x)) else 0
  have he (s) (hs : s ∈ I) : ⇑(a s) = metricRow g s := by unfold a; rw [dif_pos hs]; rfl
  refine ⟨a,contDiffOn_zero.mpr ?_,he⟩
  let D := Weighted.C₂.toReal * L
  have hd : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg (zero_le_one.trans h.cap)
  apply LipschitzOnWith.continuousOn (K := ⟨D,hd⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  rw [BoundedContinuousFunction.sub_apply,he _ hu,he _ hv]
  exact (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (h.metric_time hs x).hasDerivWithinAt)
    (fun s hs => (Reduction.row_le 0 _).trans (h.state_bound hs x)) hv hu

theorem coefficient_bc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : E → V} (ha : ContDiffOn ℝ ∞ A Reduction.domain) :
    BCPath I 0 (fun s x => A (metricRow g s x)) := by
  obtain ⟨F,hF,hc,he,_⟩ := Reduction.extension (Filled.region h.elliptic) ha
  exact (h.metric_bc.smooth_comp hF hc).congr
    (fun s hs x => he.self_of_nhdsSet (h.values_at hs x))

theorem coefficient_derivative {A : E → Op} (ha : ContDiffOn ℝ ∞ A Reduction.domain)
    (i : Fin 4) :
    BCPath I 0 (fun s x => fderiv ℝ A (metricRow g s x) (Reduction.row i (stateRow g s x))) := by
  have hu : BCPath I 0 (stateRow g) := by
    obtain ⟨w,hw,he⟩ := h.state_bc
    exact ⟨w,hw.of_le (by norm_num),he⟩
  exact (h.coefficient_bc (ha.fderiv_of_isOpen Reduction.domain_open
    (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω)))).clm_apply (hu.postcomp (Reduction.row i))

theorem derivative_bound {A : E → Op} (ha : ContDiffOn ℝ ∞ A Reduction.domain)
    (i : Fin 4) (ht : t ∈ I) (x : Domain) :
    ‖fderiv ℝ A (metricRow g t x) (Reduction.row i (stateRow g t x))‖ ≤
      partialCost (Filled.region h.elliptic) L A i := by
  apply (fderiv ℝ A (metricRow g t x)).le_of_opNorm_le
    (differential_le (Filled.region h.elliptic) ha (h.values_at ht x)) _ |>.trans
  rw [partialCost,max_eq_left (zero_le_one.trans h.cap)]
  exact mul_le_mul_of_nonneg_left (((Reduction.row i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h.state_bound ht x) (norm_nonneg (Reduction.row i)))) (le_max_left _ _)

omit h in
private theorem correction_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℝ → V} {b : Fin 3 → ℝ → V} {R : Region}
    (hl : ‖a t‖ ≤ partialCost R L Reduction.A₀ 0)
    (hr : ∀ j, ‖b j t‖ ≤ partialCost R L (fun z => Reduction.A z j) j.succ) :
    ‖Wave.familyCorrection a b t‖ ≤ cost R L := by
  rw [Wave.familyCorrection,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hl ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hr j))))) (by norm_num)

theorem coefficients (hσ : σ = -1 ∨ σ = 1) :
    ∃ c : Coefficients (Filled.region h.elliptic) L T σ (metricRow g),
      ContinuousOn c.a (Icc 0 T) ∧ ∀ j, ContinuousOn (c.b j) (Icc 0 T) := by
  obtain ⟨A,hA,hA'⟩ := h.coefficient_bc Reduction.A₀_smooth
  obtain ⟨D,hD,hD'⟩ := h.coefficient_derivative Reduction.A₀_smooth 0
  choose B hB hB' using fun j => h.coefficient_bc (Reduction.A_smooth j)
  choose C hC hC' using fun j => h.coefficient_derivative (Reduction.A_smooth j) j.succ
  let a := fun s => A (σ*s)
  let d := fun s => σ • D (σ*s)
  let b := fun j s => σ • B j (σ*s)
  let c := fun j s => σ • C j (σ*s)
  have hc : ContinuousOn (fun s => σ*s) (Icc 0 T) :=
    (continuous_const.mul continuous_id).continuousOn
  refine ⟨⟨a,d,b,c,fun _ ht x => congrFun (hA' _ (maps hσ ht)) x,?_,
    (hD.continuousOn.comp hc (maps hσ)).const_smul σ,?_,?_,?_⟩,
    hA.continuousOn.comp hc (maps hσ),fun j =>
      ((hB j).continuousOn.comp hc (maps hσ)).const_smul σ⟩
  · intro s hs j x
    exact congrArg (σ • ·) (congrFun (hB' j _ (maps hσ hs)) x)
  · intro s hs x
    have hm := maps hσ hs
    have hg := Reduction.region_subset (Filled.region h.elliptic)
      (show metricRow g (σ*s) x ∈ Reduction.region (Filled.region h.elliptic) from h.values_at hm x)
    have hd := (Reduction.A₀_smooth.contDiffAt
      (Reduction.domain_open.mem_nhds hg)).differentiableAt (by simp)
    have hg' : HasDerivAt (fun r => Reduction.A₀ (metricRow g r x))
        (fderiv ℝ Reduction.A₀ (metricRow g (σ*s) x)
          (Reduction.row 0 (stateRow g (σ*s) x))) (σ*s) :=
      HasFDerivAt.comp_hasDerivAt (l := Reduction.A₀)
        (f := fun s => metricRow g s x) (σ*s) hd.hasFDerivAt (h.metric_time hm x)
    have he : HasDerivWithinAt (fun r => A r x) (D (σ*s) x) I (σ*s) := by
      rw [hD' _ hm]
      exact hg'.hasDerivWithinAt.congr_of_mem
        (fun r hr => congrFun (hA' _ hr) x) hm
    exact signed_derivative hσ he
  · intro s hs j x
    have hm := maps hσ hs
    have hg := Reduction.region_subset (Filled.region h.elliptic)
      (show metricRow g (σ*s) x ∈ Reduction.region (Filled.region h.elliptic) from h.values_at hm x)
    have hd := ((Reduction.A_smooth j).contDiffAt
      (Reduction.domain_open.mem_nhds hg)).differentiableAt (by simp)
    have hl : HasLineDerivAt ℝ (B j (σ*s)) (C j (σ*s) x) x (axis j) := by
      rw [hB' _ _ hm,hC' _ _ hm]
      dsimp only
      rw [← h.metric_space hm]
      exact (hd.hasFDerivAt.comp x
        ((h.metric_smooth hm).differentiable (by simp) x).hasFDerivAt).hasLineDerivAt _
    exact HasDerivAt.const_smul σ hl
  · intro s hs
    have hm := maps hσ hs
    have hd : ‖d s‖ ≤ partialCost (Filled.region h.elliptic) L Reduction.A₀ 0 := by
      rw [show d s = σ • D (σ*s) from rfl,norm_sign hσ]
      exact BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x =>
        by rw [hD' _ hm]; exact h.derivative_bound Reduction.A₀_smooth _ hm x
    have hb (j) : ‖c j s‖ ≤ partialCost (Filled.region h.elliptic) L
        (fun z => Reduction.A z j) j.succ := by
      rw [show c j s = σ • C j (σ*s) from rfl,norm_sign hσ]
      exact BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x =>
        by rw [hC' _ _ hm]; exact h.derivative_bound (Reduction.A_smooth j) _ hm x
    exact correction_bound (a := d) (b := c) hd hb

end Curvature.Einstein.EndWaves.Transfer.Window
