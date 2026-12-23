import Curvature.Connection.Temporal.Continuity.Geometry
import Curvature.Connection.Temporal.Continuity.Reading
import Curvature.Coulomb.Window.MetricBounds

/-!
# The model of a normal product is valid

For `st:connection:temporal-norms:continuity`. The gradient of the lapse is expanded in the
orthonormal frame, the time derivative and the weighted divergence of the frame are those of the
product chart, and the pointwise hypotheses give the ellipticity bounds. Only the metric tail on the
individual leaf is used for the limit of the inverse metric at infinity.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal NNReal ContDiff Manifold Topology RealInnerProductSpace Matrix
  Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (axis)
open FrameAlgebra (temporalFamily)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {a b : ℝ} (N : NormalProduct C a b) {Λ c : ℝ}

theorem metric_component (α β : Fin 3) : ChartSmooth N.Ω (N.model.g α β) :=
  (N.chart.smooth_h.eval (.const (axis α))).eval (.const (axis β))

/-- The acceleration `a_i = e_i (log n)` is a boost entry of `A₀`. -/
theorem accel_entry (i : Fin 3) {z : Event} (hz : z ∈ N.Ω) :
    timeEntries N z (i.succ,0) = accelArray N z i ∧
      timeEntries N z (0,i.succ) = -accelArray N z i := by
  obtain ⟨p,rfl⟩ := N.chart.exists_point hz
  have h : accelArray N (N.chart.map p) i = C.a i p := model_acc N i p
  obtain ⟨-,h₁,h₂⟩ := C.temporal_boost i p
  rw [h]
  refine ⟨(N.chart.entry_eq 0 i.succ 0 p).symm.trans ?_,
    (N.chart.entry_eq 0 0 i.succ p).symm.trans h₂⟩
  rw [lower,Matrix.of_apply,h₁,sign,if_neg (Fin.succ_ne_zero i),one_mul]

/-- The gradient of the lapse in the orthonormal frame. -/
theorem lapse_part (α : Fin 3) {z : Event} (hz : z ∈ N.Ω) : N.model.dx α N.model.n z =
    ∑ γ, ∑ i, N.model.n z * N.model.g α γ z * N.model.e i γ z * N.model.acc i z := by
  obtain ⟨p,rfl⟩ := N.chart.exists_point hz
  have hn := (N.chart.n_pos hz).ne'
  let T : X →L[ℝ] ℝ :=
    (fderivWithin ℝ N.chart.n N.Ω (N.chart.map p)).comp (ContinuousLinearMap.inr ℝ ℝ X)
  have h₁ (i : Fin 3) : N.model.n (N.chart.map p) * N.model.acc i (N.chart.map p) =
      T (N.chart.frame i (N.chart.map p)) := by
    have h := (N.chart.smooth_n.has hz).log hn
    have he : N.model.acc i (N.chart.map p) =
        (N.chart.n (N.chart.map p))⁻¹ * T (N.chart.frame i (N.chart.map p)) :=
      DFunLike.congr_fun (h.fderivWithin (N.chart.unique _ hz)) _
    rw [he]
    exact mul_inv_cancel_left₀ hn _
  have h₂ (i : Fin 3) : N.chart.h (N.chart.map p) (axis α) (N.chart.frame i (N.chart.map p)) =
      ∑ γ, N.model.g α γ (N.chart.map p) * N.model.e i γ (N.chart.map p) := by
    rw [entries_form]
    change (Pi.single α 1 : Fin 3 → ℝ) ⬝ᵥ _ = _
    rw [single_one_dotProduct]
    rfl
  have h₃ : T (axis α) = ∑ i, N.chart.h (N.chart.map p) (axis α)
      (N.chart.frame i (N.chart.map p)) * T (N.chart.frame i (N.chart.map p)) := by
    have h := congrArg T (N.chart.expand p (axis α))
    simpa only [map_sum,map_smul,smul_eq_mul] using h
  refine h₃.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h₂,← h₁,Finset.sum_mul]
  exact Finset.sum_congr rfl fun γ _ => by ring

theorem frame_dot (j β : Fin 3) {z : Event} (hz : z ∈ N.Ω) : N.model.dt (N.model.e j β) z =
    ∑ k : Fin 3, N.model.n z * (N.model.A 0 k.succ j.succ z + N.model.A j.succ 0 k.succ z) *
      N.model.e k β z := by
  obtain ⟨p,rfl⟩ := N.chart.exists_point hz
  refine (component_der (S := N.model.toSlab) (N.chart.smooth_frame j) _ β hz).symm.trans ?_
  have h := congrArg (EuclideanSpace.proj β : X →L[ℝ] ℝ) (N.chart.frame_dot p j)
  rw [map_sum] at h
  exact h

theorem frame_divergence (j : Fin 3) {z : Event} (hz : z ∈ N.Ω) :
    ∑ α, N.model.dx α (fun y => N.model.ρ y * N.model.e j α y) z =
      N.model.ρ z * N.model.div j z := by
  refine Eq.trans (Finset.sum_congr rfl fun α _ => ?_) (N.chart.div_frame hz j)
  exact (component_der (S := N.model.toSlab) (N.chart.ρ_smooth.smul (N.chart.smooth_frame j))
    _ α hz).symm

section Bounds

variable {N} (hP : Pointwise N Λ c) {s : ℝ} (hs : s ∈ Icc a b)
include hP hs

theorem metric_form (x v : X) : Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ N.chart.gram (s,x) *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ N.chart.gram (s,x) *ᵥ v.ofLp ≤ Λ * ‖v‖ ^ 2 := by
  have h := hP.elliptic s hs x v
  rwa [entries_form] at h

theorem density_form (x : X) : Λ⁻¹ ^ (3/2 : ℝ) ≤ N.chart.ρ (s,x) ∧
    N.chart.ρ (s,x) ≤ Λ ^ (3/2 : ℝ) ∧
    (∀ v : X, Λ ^ (-5/2 : ℝ) * ‖v‖ ^ 2 ≤
      ⟪euclideanOperator (fluxMatrix N.model.ρ N.model.G (s,x)) v,v⟫) ∧
    ‖euclideanOperator (fluxMatrix N.model.ρ N.model.G (s,x))‖ ≤ Λ ^ (5/2 : ℝ) := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le hP.ratio
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Elliptic.LocalBackground.metric_matrix
    (N.chart.gram_symm (N.mem hs x)) (inv_pos.mpr hΛ)
    ((inv_le_one_of_one_le₀ hP.ratio).trans hP.ratio) (metric_form hP hs x)
  have he : fluxMatrix N.model.ρ N.model.G (s,x) =
      Real.sqrt (N.chart.gram (s,x)).det • (N.chart.gram (s,x))⁻¹ := by
    ext α β
    change N.chart.ρ (s,x) * N.model.G α β (s,x) = _
    rw [model_metric N (N.mem hs x)]
    rfl
  have e₁ : Λ⁻¹ ^ (3/2 : ℝ) / Λ = Λ ^ (-5/2 : ℝ) := by
    rw [Real.inv_rpow hΛ.le,← Real.rpow_neg hΛ.le,div_eq_mul_inv,← Real.rpow_neg_one Λ,
      ← Real.rpow_add hΛ]
    norm_num
  have e₂ : Λ ^ (3/2 : ℝ) / Λ⁻¹ = Λ ^ (5/2 : ℝ) := by
    rw [div_inv_eq_mul]
    nth_rw 2 [← Real.rpow_one Λ]
    rw [← Real.rpow_add hΛ]
    norm_num
  refine ⟨h₁,h₂,fun v => ?_,?_⟩
  · have hi : ⟪euclideanOperator (fluxMatrix N.model.ρ N.model.G (s,x)) v,v⟫ =
        v.ofLp ⬝ᵥ (fluxMatrix N.model.ρ N.model.G (s,x)) *ᵥ v.ofLp := by
      rw [euclideanOperator_apply,PiLp.inner_apply,dotProduct]
      exact Finset.sum_congr rfl fun i _ => rfl
    rw [hi,he,← e₁]
    exact (h₃ v).1
  · rw [he,← e₂]
    exact h₄

/-- The metric tends to the identity at infinity on the leaf. -/
theorem metric_limit (α β : Fin 3) :
    Tendsto (fun x : X => N.chart.gram (s,x) α β - if α = β then 1 else 0) (cocompact X)
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (hP.tail s hs).eventually (Iic_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
  obtain ⟨R,hR⟩ := h.exists
  have hc : Continuous fun x : X => metricArray N (s,x) - identityArray := by
    refine Continuous.sub ?_ continuous_const
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    exact (Slab.slice_smooth (S := N.model.toSlab) hs (metric_component N k.1 k.2)).continuous
  have ho : IsOpen {x : X | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [mem_cocompact'.mpr ⟨Metric.closedBall 0 R,isCompact_closedBall 0 R,
    fun x (hx : ¬ x ∈ {x : X | R < ‖x‖}) => by
      rw [mem_closedBall_zero_iff]
      exact not_lt.mp hx⟩] with x hx
  have hb := Harmonic.continuous_bound ho hc.continuousOn (half_pos hε).le hR hx
  rw [Real.dist_eq,sub_zero,← Real.norm_eq_abs]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact (PiLp.norm_apply_le (metricArray N (s,x) - identityArray) (α,β)).trans hb

/-- The entries of the inverse metric are bounded on the slab. -/
theorem inverse_bound (x : X) (α β : Fin 3) : |N.chart.inv (s,x) α β| ≤ √3 * Λ := by
  have hm := (Coulomb.Window.metric_bounds (N.chart.gram_symm (N.mem hs x)) hP.ratio fun v => by
    have h := metric_form hP hs x (WithLp.toLp 2 v)
    rwa [EuclideanSpace.real_norm_sq_eq] at h).2.1
  refine le_trans (Real.abs_le_sqrt ?_) hm
  refine (Finset.single_le_sum (f := fun j => (N.chart.gram (s,x))⁻¹ α j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ β)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, (N.chart.gram (s,x))⁻¹ i j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ α)

/-- The inverse metric tends to the identity at infinity on the leaf. -/
theorem inverse_limit (α β : Fin 3) :
    Tendsto (fun x : X => N.model.G α β (s,x)) (cocompact X) (𝓝 (if α = β then 1 else 0)) := by
  have he (x : X) : N.model.G α β (s,x) = (if α = β then 1 else 0) -
      ∑ γ, N.chart.inv (s,x) α γ * (N.chart.gram (s,x) γ β - if γ = β then 1 else 0) := by
    have hz := N.mem hs x
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul (N.chart.gram (s,x))
      (N.chart.det_pos hz).ne'.isUnit) α) β
    rw [Matrix.mul_apply,Matrix.one_apply] at h
    rw [model_metric N hz]
    simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    rw [show ∑ γ, N.chart.inv (s,x) α γ * N.chart.gram (s,x) γ β = _ from h]
    ring
  have hl : Tendsto (fun x : X => ∑ γ, N.chart.inv (s,x) α γ *
      (N.chart.gram (s,x) γ β - if γ = β then 1 else 0)) (cocompact X) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (f := fun γ (x : X) =>
      N.chart.inv (s,x) α γ * (N.chart.gram (s,x) γ β - if γ = β then 1 else 0))
        (x := cocompact X) (a := fun _ => 0) fun γ _ => by
      refine squeeze_zero_norm (a := fun x : X => √3 * Λ *
        ‖N.chart.gram (s,x) γ β - if γ = β then 1 else 0‖) (fun x => ?_) ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (inverse_bound hP hs x α γ) (norm_nonneg _)
      · have h := (metric_limit hP hs γ β).norm.const_mul (√3 * Λ)
        rwa [norm_zero,mul_zero] at h
    rwa [Finset.sum_const_zero] at h
  have h := (tendsto_const_nhds (x := if α = β then (1:ℝ) else 0)).sub hl
  rw [sub_zero] at h
  exact h.congr fun x => (he x).symm

end Bounds

/-- **The model of a normal product is valid.** -/
theorem model_valid (hP : Pointwise N Λ c) {L : Fin 4 → Fin 4 → SignedList temporalFamily}
    (hL : ∀ α β p, C.lap (fun q => C.A 0 q α β) p = C.signed (L α β) p) :
    N.model.Valid L Λ where
  ratio := hP.ratio
  smooth_n := N.chart.smooth_n
  smooth_ρ := N.chart.ρ_smooth
  smooth_g := metric_component N
  smooth_e := frame_component N
  smooth_A := N.chart.entry_smooth
  smooth_acc i := (log_smooth N).along N.chart.unique
    ((ChartSmooth.const _).pair (N.chart.smooth_frame i))
  lapse_pos _ hz := N.chart.n_pos hz
  skew α β z hz := by
    obtain ⟨p,rfl⟩ := N.chart.exists_point hz
    change N.chart.entry 0 α β _ = -N.chart.entry 0 β α _
    rw [← N.chart.entry_eq,← N.chart.entry_eq]
    exact C.lower_A 0 α β
  lapse_part α _ hz := lapse_part N α hz
  frame_dot j β _ hz := frame_dot N j β hz
  divergence j _ hz := frame_divergence N j hz
  source α β z hz := by
    obtain ⟨p,rfl⟩ := N.chart.exists_point hz
    exact model_source N hL α β p
  density s hs x := by
    have hΛ : 0 < Λ := zero_lt_one.trans_le hP.ratio
    have h := density_form hP hs x
    change |N.chart.ρ (s,x)| ≤ _
    rw [abs_of_nonneg ((Real.rpow_nonneg (inv_pos.mpr hΛ).le _).trans h.1)]
    exact h.2.1
  lower s hs x := (density_form hP hs x).2.2.1
  upper s hs x := (density_form hP hs x).2.2.2
  decay s hs α β := inverse_limit hP hs α β

end Curvature.Connection.Temporal.Continuity
