import Curvature.Einstein.State.Path
import Curvature.Einstein.State.Graph
import Curvature.Einstein.FilledRegions

/-!
# Stationary starting state and the metric range estimate

Step 2 of `st:fd029-3:iteration-bounds`. The first path has vanishing
time row and keeps all three given spatial rows. The size estimate is
a contraction at every integer order. For an evolved path it suffices
to integrate a uniform velocity bound over the oriented interval.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Reduction (E State decode)
open Weighted (MemSobolev)
open Sobolev (axis)

variable {T t Λ H : ℝ} {G₀ : Domain → E} {U₀ : Domain → State} {Y : Field State}

/-- Reassemble the exact time row and the three classical spatial rows. -/
def initialState (G₀ v₀ : Domain → E) (x : Domain) : State :=
  Reduction.pack (Fin.cons (v₀ x) (fun i => fderiv ℝ G₀ x (axis i)))

@[simp] theorem initialState_time (G₀ v₀ : Domain → E) (x : Domain) :
    Reduction.row 0 (initialState G₀ v₀ x) = v₀ x := by simp [initialState]

@[simp] theorem initialState_space (G₀ v₀ : Domain → E) (x : Domain) (i : Fin 3) :
    Reduction.row i.succ (initialState G₀ v₀ x) = fderiv ℝ G₀ x (axis i) := by simp [initialState]

theorem initialState_iff {v₀ : Domain → E} :
    U₀ = initialState G₀ v₀ ↔ (∀ x, Reduction.row 0 (U₀ x) = v₀ x) ∧
      ∀ x j, fderiv ℝ G₀ x (axis j) = Reduction.row j.succ (U₀ x) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hv,hg⟩
    funext x
    apply Reduction.state_ext
    intro i
    cases i using Fin.cases
    · rw [hv,initialState_time]
    · rw [initialState_space,hg]

theorem exists_initial (G₀ v₀ : Domain → E) :
    ∃! U₀ : Domain → State, (∀ x, Reduction.row 0 (U₀ x) = v₀ x) ∧
      ∀ x j, fderiv ℝ G₀ x (axis j) = Reduction.row j.succ (U₀ x) :=
  ⟨initialState G₀ v₀,initialState_iff.mp rfl,fun _ H => initialState_iff.mpr H⟩

set_option backward.isDefEq.respectTransparency false in
theorem initialState_smooth {v₀ : Domain → E} (hG : ContDiff ℝ ∞ G₀) (hv : ContDiff ℝ ∞ v₀) :
    ContDiff ℝ ∞ (initialState G₀ v₀) := by
  change ContDiff ℝ ∞ (Reduction.pack ∘ (fun x => Fin.cons (v₀ x) (fun i => fderiv ℝ G₀ x (axis i))))
  have hP := ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (n := ∞) Reduction.pack
  refine hP.comp ?_
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact hv
  | succ i =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ G₀) := hG.fderiv_right (by simp)
    exact hd.clm_apply (contDiff_const (c := axis i))

/-- Orthogonal projection that deletes only the velocity. -/
def zeroTime : Reduction.Op :=
  ContinuousLinearMap.id ℝ _ - Reduction.timeRow.comp (Reduction.row 0)

def stationary (U₀ : Domain → State) : Domain → State := zeroTime ∘ U₀

@[simp] theorem zeroTime_time (u : State) : Reduction.row 0 (zeroTime u) = 0 := by
  simp [zeroTime,Reduction.row_timeRow]

@[simp] theorem zeroTime_space (u : State) (j : Fin 3) :
    Reduction.row j.succ (zeroTime u) = Reduction.row j.succ u := by
  simp [zeroTime,Reduction.row_timeRow]

theorem norm_zeroTime (u : State) : ‖zeroTime u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Reduction.norm_sq,Reduction.norm_sq]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [zeroTime_time,zeroTime_space,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_add]
  exact le_add_of_nonneg_left (sq_nonneg _)

@[simp] theorem stationary_time (U₀ : Domain → State) (x : Domain) :
    Reduction.row 0 (stationary U₀ x) = 0 := zeroTime_time _

@[simp] theorem stationary_space (U₀ : Domain → State) (x : Domain) (j : Fin 3) :
    Reduction.row j.succ (stationary U₀ x) = Reduction.row j.succ (U₀ x) :=
  zeroTime_space _ _

theorem stationary_gradient (hg : ∀ x j,
    fderiv ℝ G₀ x (axis j) = Reduction.row j.succ (U₀ x)) (x : Domain) :
    stationary U₀ x = Reduction.pack (Fin.cons (0:E) (fun j => fderiv ℝ G₀ x (axis j))) := by
  apply Reduction.state_ext
  intro i
  cases i using Fin.cases <;> simp [hg]

theorem stationary_initial (G₀ v₀ : Domain → E) :
    stationary (initialState G₀ v₀) = initialState G₀ 0 := by
  apply initialState_iff.mpr
  exact ⟨fun _ => stationary_time _ _, fun x j =>
    ((stationary_space _ x j).trans (initialState_space _ _ x j)).symm⟩

theorem stationary_mem {m : ℕ} (hU : MemSobolev ⊤ m U₀) :
    MemSobolev ⊤ m (stationary U₀) := hU.linear zeroTime

theorem stationary_size {m : ℕ} (hU : MemSobolev ⊤ m U₀) :
    size m (stationary U₀) ≤ size m U₀ := by
  apply ENNReal.toReal_mono hU.2.ne
  apply ENNReal.rpow_le_rpow _ (by norm_num : (0:ℝ) ≤ 1/2)
  unfold Weighted.unweightedSq stationary
  refine Finset.sum_le_sum fun α _ => pow_le_pow_left₀ (zero_le) ?_ 2
  rw [eLpNorm_congr_ae (hU.1.derivative_linear zeroTime α)]
  exact eLpNorm_mono fun x => norm_zeroTime _

theorem stationary_pathSize {m : ℕ} (hU : MemSobolev ⊤ m U₀) (hT : 0 ≤ T) :
    pathSize (Icc (-T) T) m (fun _ => stationary U₀) ≤ size m U₀ := by
  apply csSup_le
  · exact (nonempty_Icc.mpr ((neg_nonpos.mpr hT).trans hT)).image _
  · rintro _ ⟨s,_,rfl⟩
    exact stationary_size hU

theorem stationary_curve (I : Set ℝ) (k : ℕ∞) (hU : ContDiff ℝ ∞ U₀)
    (hu : ∀ m, MemSobolev ⊤ m U₀) : Curve I k (fun _ => stationary U₀) := by
  refine ⟨fun _ _ => zeroTime.continuous.comp hU.continuous,fun m => ?_⟩
  obtain ⟨u,he,_⟩ := (stationary_mem (hu m)).exists_realSpace
  exact ⟨fun _ => u,contDiffOn_const,fun _ _ => he⟩

theorem stationary_primitive (G₀ : Domain → E) (U₀ : Domain → State) (t : ℝ) :
    evolveMetric G₀ (fun _ => stationary U₀) t = G₀ := by
  funext x
  simp [evolveMetric,primitive,velocity]

theorem initial_K (hΛ : 1 ≤ Λ) (hC : ∀ x, decode (G₀ x) ∈ Filled.C Λ) (x : Domain) :
    decode (G₀ x) ∈ Filled.K Λ := Filled.C_subset_K hΛ (hC x)

theorem initial_outer (hΛ : 1 ≤ Λ) (hC : ∀ x, decode (G₀ x) ∈ Filled.C Λ) (x : Domain) :
    decode (G₀ x) ∈ (Filled.outer hΛ).carrier := Filled.K_subset hΛ (initial_K hΛ hC x)

theorem stationary_path (hΛ : 1 ≤ Λ) (hT : 0 < T) (hT₁ : T ≤ 1) (hG : ContDiff ℝ ∞ G₀)
    (hC : ∀ x, decode (G₀ x) ∈ Filled.C Λ) (hU : ContDiff ℝ ∞ U₀)
    (hu : ∀ m, MemSobolev ⊤ m U₀)
    (hg : ∀ x j, fderiv ℝ G₀ x (axis j) = Reduction.row j.succ (U₀ x)) :
    SmoothPath (canonical hΛ) (Filled.outer hΛ) T (fun _ => G₀) (fun _ => stationary U₀) := by
  refine ⟨⟨canonical_pair hΛ,hT,hT₁,(hG.continuous.comp continuous_snd).continuousOn,
    fun _ _ => initial_outer hΛ hC,stationary_curve _ _ hU hu,hG,
    fun t _ => (stationary_primitive G₀ U₀ t).symm,fun _ _ x => ?_⟩,
    stationary_curve _ _ hU hu⟩
  exact ⟨hG.differentiable (by simp) x,fun j => (hg x j).trans (stationary_space U₀ x j).symm⟩

/-- Only the spatial dimension and Sobolev order enter this constant. -/
def velocityBound : ℝ := max 1 Weighted.C₂.toReal

theorem one_le_velocityBound : 1 ≤ velocityBound := le_max_left _ _

theorem velocityBound_pos : 0 < velocityBound := zero_lt_one.trans_le one_le_velocityBound

theorem Curve.velocity_bound {I : Set ℝ} {k : ℕ∞} (hY : Curve I k Y) (ht : t ∈ I)
    (x : Domain) : ‖velocity Y t x‖ ≤ velocityBound * size 2 (Y t) := by
  have hm := hY.memSobolev 2 ht
  have hb : ‖Y t x‖ ≤ Weighted.C₂.toReal * size 2 (Y t) := by
    simpa only [size,toReal_enorm,ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_lt_top Weighted.C₂_lt_top hm.2).ne
        (hm.continuous_two_bound (hY.continuous t ht) x)
  exact (Reduction.row_le 0 _).trans (hb.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg))

theorem Curve.metric_increment {k : ℕ∞} (hY : Curve (Icc (-T) T) k Y)
    (hH : ∀ s ∈ Icc (-T) T, size 2 (Y s) ≤ H) (ht : t ∈ Icc (-T) T) (x : Domain) :
    ‖primitive (velocity Y) t x‖ ≤ T * velocityBound * H := by
  have ht' := abs_le.mpr ht
  have hz : (0:ℝ) ∈ Icc (-T) T := by
    have := (abs_nonneg t).trans ht'
    exact ⟨neg_nonpos.mpr this,this⟩
  have hs : uIoc (0:ℝ) t ⊆ Icc (-T) T := by
    intro s h
    exact ⟨(le_min hz.1 ht.1).trans h.1.le,h.2.trans (max_le hz.2 ht.2)⟩
  have hn : 0 ≤ H := ENNReal.toReal_nonneg.trans (hH _ ht)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => velocity Y s x) (a := 0) (b := t) (C := velocityBound * H)
    (fun s hu => (hY.velocity_bound (hs hu) x).trans
      (mul_le_mul_of_nonneg_left (hH s (hs hu)) velocityBound_pos.le))).trans ?_
  rw [sub_zero,mul_comm (velocityBound * H),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' velocityBound_pos.le) hn

theorem evolveMetric_mem {k : ℕ∞} (hΛ : 1 ≤ Λ) (hC : ∀ x, decode (G₀ x) ∈ Filled.C Λ)
    (hY : Curve (Icc (-T) T) k Y) (hH : ∀ s ∈ Icc (-T) T, size 2 (Y s) ≤ H)
    (hT : T * velocityBound * H ≤ Filled.delta Λ / 2)
    (ht : t ∈ Icc (-T) T) (x : Domain) : decode (evolveMetric G₀ Y t x) ∈ Filled.K Λ := by
  refine (Filled.mem_K_iff_exists hΛ).mpr ⟨_,hC x,?_⟩
  rw [evolveMetric,map_add,add_sub_cancel_left]
  refine (op_le_entryNorm _).trans ?_
  rw [← norm_entryEquiv,decode,ContinuousLinearEquiv.apply_symm_apply]
  exact (hY.metric_increment hH ht x).trans hT

theorem evolveMetric_outer {k : ℕ∞} (hΛ : 1 ≤ Λ) (hC : ∀ x, decode (G₀ x) ∈ Filled.C Λ)
    (hY : Curve (Icc (-T) T) k Y) (hH : ∀ s ∈ Icc (-T) T, size 2 (Y s) ≤ H)
    (hT : T * velocityBound * H ≤ Filled.delta Λ / 2)
    (ht : t ∈ Icc (-T) T) (x : Domain) :
    decode (evolveMetric G₀ Y t x) ∈ (Filled.outer hΛ).carrier :=
  Filled.K_subset hΛ (evolveMetric_mem hΛ hC hY hH hT ht x)

end Curvature.Einstein.Iteration
