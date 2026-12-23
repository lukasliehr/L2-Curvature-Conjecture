import Curvature.Aggregation.ScalarSmoothing.Result
import Curvature.Aggregation.SpectralSum.SlabParts
import Curvature.Aggregation.SpectralSum.SliceTrace

/-!
# The slab in the transported labels of one angle

For Lemma `st:fd147-1:localized-pairing`, the pairing at a fixed angle. The inverse `x(t,v,y)` of
the transported chart is smooth up to both caps jointly in time and labels. Hence the level
velocity `∂_v x` is continuous, `|∂_v x| ≤ K`, and a bounded part of the slab has bounded labels.
The time is projected to `[0,S]`, so that all pulled-back fields are defined and continuous
everywhere.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open SpectralSum
open Strategy.Provisional (planeCoordinates)
open TransportCap (Plane Regular)

namespace SpectralSum

/-- The spatial differential of a field which is smooth up to both caps is continuous there. -/
theorem fibre_fderiv_continuousOn {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : ℝ} (hS : 0 < S) {F : ℝ × E → G}
    (hF : ContDiffOn ℝ ∞ F (Icc 0 S ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (fun y => F (p.1,y)) p.2) (Icc 0 S ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc 0 S ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  have h1 : ContinuousOn (fun p : ℝ × E => (fderivWithin ℝ F (Icc 0 S ×ˢ univ) p).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) (Icc 0 S ×ˢ univ) :=
    (hF.continuousOn_fderivWithin hu (by simp)).clm_comp continuousOn_const
  refine h1.congr fun p hp => ?_
  have h2 : HasFDerivAt (fun y : E => (p.1,y)) (.inr ℝ ℝ E) p.2 := hasFDerivAt_prodMk_right _ _
  have h3 : HasFDerivWithinAt F (fderivWithin ℝ F (Icc 0 S ×ˢ univ) p) (Icc 0 S ×ˢ univ)
      ((fun y : E => (p.1,y)) p.2) := (hF.differentiableOn (by simp) p hp).hasFDerivWithinAt
  exact (hasFDerivWithinAt_univ.mp
    (h3.comp p.2 h2.hasFDerivWithinAt fun y _ => ⟨hp.1,mem_univ y⟩)).fderiv

/-- `|Df(w)| ≤ |D_xf||w|`. -/
theorem spaceD_le_slope (f : ℝ × Space → ℂ) (x : ℝ × Space) (w : Space) :
    ‖spaceD f x w‖ ≤ cartSlope f x * ‖w‖ := by
  have h1 : ‖spaceD f x w‖ ≤ ∑ i, ‖spaceD f x (unitVec i)‖ * |w i| := by
    conv_lhs => rw [← sum_unitVec w]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul,norm_smul,Real.norm_eq_abs,mul_comm]
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
  rw [cartSlope,EuclideanSpace.norm_eq]
  rfl

end SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η) (θ : Sphere)

/-! ### Regularity of the chart -/

/-- The inverse of the transported chart is smooth jointly in time and labels. -/
theorem chart_smooth : ContDiffOn ℝ ∞
    (fun p : ℝ × (ℝ × Plane) => (X.charts.chart θ).x p.1 p.2) (Icc 0 S ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × Space) => (X.charts.chart θ).x p.1
      (p.2.1,planeCoordinates (X.charts.basis θ) p.2.2)) (Icc 0 S ×ˢ univ) :=
    fun p hp => ((X.charts.smooth_inverse.fixed (mem_univ θ)) p hp).regular hp
  have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × Plane) =>
      (p.1,(p.2.1,planeVector (X.charts.basis θ) p.2.2)) := by
    unfold planeVector
    fun_prop
  refine (h1.comp h2.contDiffOn fun p hp => ⟨hp.1,mem_univ _⟩).congr fun p _ => ?_
  change _ = (X.charts.chart θ).x p.1
    (p.2.1,planeCoordinates (X.charts.basis θ) (planeVector (X.charts.basis θ) p.2.2))
  rw [planeCoordinates_vector]

/-- The labels `y` are continuous on the closed slab. -/
theorem chart_labels_continuousOn :
    ContinuousOn (fun x : ℝ × Space => (X.charts.chart θ).y x.1 x.2) (closedSlab S) := by
  have h1 : ContinuousOn (fun x : ℝ × Space =>
      planeVector (X.charts.basis θ) ((X.charts.chart θ).y x.1 x.2)) (closedSlab S) :=
    fun x hx => (((X.charts.smooth.fixed (mem_univ θ)) x hx).regular hx).continuousWithinAt
  have h2 : Continuous (planeCoordinates (X.charts.basis θ)) := by
    unfold planeCoordinates
    fun_prop
  exact (h2.comp_continuousOn h1).congr fun x _ => (planeCoordinates_vector _ _).symm

/-- The point of the slab with the level `v`, the time `t`, projected to `[0,S]`, and the label
`y`. -/
def levelMap (q : ℝ × (ℝ × Plane)) : ℝ × Space :=
  (X.charts.chart θ).slide (q.2.1,(q.1,q.2.2))

theorem levelMap_time (q : ℝ × (ℝ × Plane)) : (X.levelMap θ q).1 ∈ Icc 0 S :=
  (X.charts.chart θ).slide_mem _

theorem levelMap_eq {v : ℝ} {z : ℝ × Plane} (hz : z.1 ∈ Icc 0 S) :
    X.levelMap θ (v,z) = (z.1,(X.charts.chart θ).x z.1 (v,z.2)) :=
  (X.charts.chart θ).slide_eq (q := (z.1,(v,z.2))) hz

/-- The phase of the point is the level. -/
theorem levelMap_phase (q : ℝ × (ℝ × Plane)) :
    X.phase.u ((X.levelMap θ q).1,(X.levelMap θ q).2,θ) = q.1 :=
  (X.charts.chart θ).level _ (X.levelMap_time θ q) (q.1,q.2.2)

theorem level_clamp_continuous : Continuous fun q : ℝ × (ℝ × Plane) =>
    ((projIcc 0 S X.datum.pos.le q.2.1 : ℝ),(q.1,q.2.2)) :=
  ((TransportCap.RayChart.clamp_continuous X.datum.pos).comp continuous_snd.fst).prodMk
    (continuous_fst.prodMk continuous_snd.snd)

theorem levelMap_continuous : Continuous (X.levelMap θ) := by
  have h1 : Continuous fun q : ℝ × (ℝ × Plane) =>
      (X.charts.chart θ).x (projIcc 0 S X.datum.pos.le q.2.1) (q.1,q.2.2) :=
    (X.chart_smooth θ).continuousOn.comp_continuous X.level_clamp_continuous
      fun q => ⟨(projIcc 0 S X.datum.pos.le q.2.1).property,mem_univ _⟩
  exact X.level_clamp_continuous.fst.prodMk h1

/-- A field which is continuous on the closed slab is continuous in the labels. -/
theorem level_pull_continuous {E : Type*} [TopologicalSpace E] {f : ℝ × Space → E}
    (hf : ContinuousOn f (closedSlab S)) : Continuous fun q => f (X.levelMap θ q) :=
  hf.comp_continuous (X.levelMap_continuous θ) fun q => ⟨X.levelMap_time θ q,mem_univ _⟩

/-! ### The level velocity -/

/-- The velocity `∂_v x` at fixed time and label. -/
def levelSpeed (q : ℝ × (ℝ × Plane)) : Space :=
  fderiv ℝ ((X.charts.chart θ).x (projIcc 0 S X.datum.pos.le q.2.1)) (q.1,q.2.2) (1,0)

theorem levelSpeed_continuous : Continuous (X.levelSpeed θ) := by
  have h1 := (fibre_fderiv_continuousOn X.datum.pos (X.chart_smooth θ)).comp_continuous
    X.level_clamp_continuous
      fun q => ⟨(projIcc 0 S X.datum.pos.le q.2.1).property,mem_univ _⟩
  exact h1.clm_apply continuous_const

/-- `|∂_v x| ≤ K`, from the comparison of the metric in both coordinates. -/
theorem levelSpeed_norm (q : ℝ × (ℝ × Plane)) : ‖X.levelSpeed θ q‖ ≤ C.K := by
  have hK : 0 < C.K := zero_lt_one.trans_le C.one_le_K
  have ht := (projIcc 0 S X.datum.pos.le q.2.1).property
  have h1 := ((X.charts.chart θ).label _ ht (q.1,q.2.2) (1,0)).2
  have h2 := (X.compared (X.levelMap θ q) (X.levelMap_time θ q) (X.levelSpeed θ q)).1
  have h3 : C.K⁻¹ * ‖X.levelSpeed θ q‖ ^ 2 ≤ C.K := by
    refine (h2.trans h1).trans_eq ?_
    norm_num
  have h4 : ‖X.levelSpeed θ q‖ ^ 2 ≤ C.K ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left h3 hK.le
    rwa [← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul,← sq] at h5
  exact (sq_le_sq₀ (norm_nonneg _) hK.le).mp h4

/-- The level derivative of a pulled-back field. -/
theorem level_hasDerivAt {G : ℝ × Space → ℂ} (hG : SpaceC1 S G) (v : ℝ) (z : ℝ × Plane) :
    HasDerivAt (fun v => G (X.levelMap θ (v,z)))
      (spaceD G (X.levelMap θ (v,z)) (X.levelSpeed θ (v,z))) v := by
  have ht := (projIcc 0 S X.datum.pos.le z.1).property
  have h1 : HasFDerivAt ((X.charts.chart θ).x (projIcc 0 S X.datum.pos.le z.1))
      (fderiv ℝ ((X.charts.chart θ).x (projIcc 0 S X.datum.pos.le z.1)) (v,z.2)) (v,z.2) :=
    (((X.charts.chart θ).smooth_x _ ht).differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun v : ℝ => (v,z.2)) ((1:ℝ),(0:Plane)) v :=
    (hasDerivAt_id v).prodMk (hasDerivAt_const v z.2)
  have h3 : HasDerivAt (fun v : ℝ => (X.charts.chart θ).x (projIcc 0 S X.datum.pos.le z.1) (v,z.2))
      (X.levelSpeed θ (v,z)) v := HasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (v,z.2)) v h1 h2
  exact HasFDerivAt.comp_hasDerivAt
    (f := fun v : ℝ => (X.charts.chart θ).x (projIcc 0 S X.datum.pos.le z.1) (v,z.2)) v
    (hG.hasFDerivAt (X.levelMap_time θ (v,z))) h3

/-- `|∂_v(G ∘ x)| ≤ K|D_xG|`. -/
theorem level_derivative_le (G : ℝ × Space → ℂ) (q : ℝ × (ℝ × Plane)) :
    ‖spaceD G (X.levelMap θ q) (X.levelSpeed θ q)‖ ≤ C.K * cartSlope G (X.levelMap θ q) := by
  refine (spaceD_le_slope G _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (X.levelSpeed_norm θ q) (cartSlope_nonneg _ _)

/-- The labels of a bounded part of the slab are bounded. -/
theorem levels_bounded (R : ℝ) : ∃ R' : ℝ, ∀ q : ℝ × (ℝ × Plane),
    ‖(X.levelMap θ q).2‖ ≤ R → |q.1| ≤ R' ∧ ‖q.2.2‖ ≤ R' := by
  have h1 : ContinuousOn (fun x : ℝ × Space =>
      (X.phase.u (x.1,x.2,θ),(X.charts.chart θ).y x.1 x.2)) (closedSlab S) :=
    (X.phase_smooth.at_angle θ).continuousOn.prodMk (X.chart_labels_continuousOn θ)
  have h2 : IsCompact (Icc 0 S ×ˢ closedBall (0:Space) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨R',hR'⟩ := h2.exists_bound_of_continuousOn (h1.mono (prod_mono_right (subset_univ _)))
  refine ⟨R',fun q hq => ?_⟩
  have h3 := hR' (X.levelMap θ q) ⟨X.levelMap_time θ q,by rwa [mem_closedBall_zero_iff]⟩
  have h4 : (X.charts.chart θ).y (X.levelMap θ q).1 (X.levelMap θ q).2 = q.2.2 :=
    (X.charts.chart θ).right _ (X.levelMap_time θ q) (q.1,q.2.2)
  rw [X.levelMap_phase θ q,h4] at h3
  exact ⟨(norm_fst_le (q.1,q.2.2)).trans h3,(norm_snd_le (q.1,q.2.2)).trans h3⟩

end SignedPrefix

end Curvature.Aggregation
