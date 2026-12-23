import Curvature.Optical.Buffer.ConnectionTrace

/-!
# Localized connection traces and frame derivatives

For `st:fd093-1:connection`. The section bounds for 𝒜 and 𝒜₀ on the ball of radius r hold at every
time of the slab. Tonelli's formula for the face measure and `S ≤ 1` turn a bound on all sections
into the same bound on the face. The constant is an explicit function of `r`, `Λ`, `A` and C.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (sliceVolume sectionArea face)

variable {S Λ A r : ℝ} (B : BufferSlab S Λ)

/-- A bound for the norms on all sections in a ball bounds the norm on the face over `[0,S]`. -/
theorem bulk_le {g : ℝ × Space → ℝ} (hg : ContinuousOn g (Icc 0 S ×ˢ univ)) {c : ℝ≥0∞}
    (θ : Sphere) (v : ℝ) (hc : ∀ t ∈ Icc 0 S, eLpNorm (fun x => g (t,x)) 2
      ((sectionArea B.phase t v θ).restrict (Metric.closedBall 0 r)) ≤ c) :
    eLpNorm g 2 ((face B.phase v θ).restrict (Icc 0 S ×ˢ Metric.closedBall 0 r)) ≤ c := by
  classical
  let U : Set Space := Metric.closedBall 0 r
  let K : Set (ℝ × Space) := Icc 0 S ×ˢ U
  have hU : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hK : MeasurableSet K := measurableSet_Icc.prod hU
  let G : ℝ × Space → ℝ≥0∞ := K.indicator fun p => ‖g p‖ₑ ^ (2:ℝ)
  have hG : Measurable G := by
    have h1 : ContinuousOn (fun p => ‖g p‖ₑ ^ (2:ℝ)) K :=
      (ENNReal.continuous_rpow_const.comp continuous_enorm).comp_continuousOn
        (hg.mono (prod_mono_right (subset_univ _)))
    have h2 := h1.measurable_piecewise
      (show ContinuousOn (0 : ℝ × Space → ℝ≥0∞) Kᶜ from continuousOn_const) hK
    rwa [piecewise_eq_indicator] at h2
  have h1 : ∫⁻ p in K, ‖g p‖ₑ ^ (2:ℝ) ∂face B.phase v θ ≤ c ^ (2:ℝ) := by
    rw [← lintegral_indicator hK]
    refine (PhaseSlab.lintegral_face B.phase hG v θ).trans_le ?_
    calc ∫⁻ t in Icc 0 S, ∫⁻ x, G (t,x) ∂sectionArea B.phase t v θ
        ≤ ∫⁻ _ in Icc 0 S, c ^ (2:ℝ) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have h2 : ∀ x, G (t,x) = U.indicator (fun x => ‖g (t,x)‖ₑ ^ (2:ℝ)) x := fun x => by
            by_cases hx : x ∈ U
            · rw [indicator_of_mem hx]
              exact indicator_of_mem (show (t,x) ∈ K from ⟨ht,hx⟩) _
            · rw [indicator_of_notMem hx]
              exact indicator_of_notMem (fun h => hx h.2) _
          rw [lintegral_congr h2,lintegral_indicator hU]
          have h3 := ENNReal.rpow_le_rpow (hc t ht) (by norm_num : (0:ℝ) ≤ 2)
          rwa [norm_two,← ENNReal.rpow_mul,show (1/2:ℝ) * 2 = 1 by norm_num,
            ENNReal.rpow_one] at h3
      _ = c ^ (2:ℝ) * ENNReal.ofReal S := by
          rw [setLIntegral_const,Real.volume_Icc,sub_zero]
      _ ≤ c ^ (2:ℝ) := by
          refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal B.S_le) _).trans_eq ?_
          rw [ENNReal.ofReal_one,mul_one]
  rw [norm_two]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul]
  norm_num

/-- The constant `M_𝒜`, a function of `r₂`, `Λ`, `A`, the frame constant and the profile. -/
def connectionConst (r Λ A C : ℝ) : ℝ :=
  max 1 (4*A^3*C*(2 + (1 + cutoffSlope r Λ) * (8*Λ^(3/2:ℝ)*(r+1)^3)^(1/4:ℝ)))

theorem one_le_connectionConst (r Λ A C : ℝ) : 1 ≤ connectionConst r Λ A C := le_max_left _ _

variable {ι : Type*} [Fintype ι] {f : ι → ℝ × Space → ℝ}

theorem size_continuousOn {hS : 0 < S}
    (hf : ∀ i, SmoothFunction (Time.Domain.closedInterval hS) Space (f i)) :
    ContinuousOn (SliceFrame.size f) (Icc 0 S ×ˢ univ) :=
  (continuousOn_finsetSum _ fun i _ => (PhaseSlab.smooth_continuousOn (hf i)).pow 2).sqrt

namespace BufferInput

variable {I₀ C η R : ℝ} (B : BufferInput S Λ A I₀ C η R)

/-- The four slice norms of the connection arrays are at most `C_𝒜η` at every time. -/
theorem slice_norms {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => SliceFrame.size B.frame.spatial (t,x)) 2 (sliceVolume B.slab t) ≤
        ENNReal.ofReal (C*η) ∧
      eLpNorm (fun x => SliceFrame.dsize B.slab B.frame.spatial (t,x)) 2
        (sliceVolume B.slab t) ≤ ENNReal.ofReal (C*η) ∧
      eLpNorm (fun x => SliceFrame.size B.frame.temporal (t,x)) 4 (sliceVolume B.slab t) ≤
        ENNReal.ofReal (C*η) ∧
      eLpNorm (fun x => SliceFrame.dsize B.slab B.frame.temporal (t,x)) 2
        (sliceVolume B.slab t) ≤ ENNReal.ofReal (C*η) := by
  have h : B.frame.total t ≤ ENNReal.ofReal (C*η) :=
    (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => B.frame.total t) t ht).trans B.small
  rw [SliceFrame.total] at h
  exact ⟨(le_self_add.trans (le_self_add.trans le_self_add)).trans h,
    (le_add_self.trans (le_self_add.trans le_self_add)).trans h,
    (le_add_self.trans le_self_add).trans h,le_add_self.trans h⟩

/-- `st:fd093-1:connection`, the localized traces: the sum of the norms of 𝒜 and 𝒜₀ on the sections
in the ball of radius r, uniformly in time, and of their norms on the face over `[0,S]` is at most
`M_𝒜η`, for all levels and angles. -/
theorem connection_traces (hr : 0 < r) (v : ℝ) (θ : Sphere) :
    (⨆ t ∈ Icc 0 S,
        (eLpNorm (fun x => SliceFrame.size B.frame.spatial (t,x)) 2
          ((sectionArea B.phase t v θ).restrict (Metric.closedBall 0 r)) +
        eLpNorm (fun x => SliceFrame.size B.frame.temporal (t,x)) 2
          ((sectionArea B.phase t v θ).restrict (Metric.closedBall 0 r)))) +
      (eLpNorm (SliceFrame.size B.frame.spatial) 2
          ((face B.phase v θ).restrict (Icc 0 S ×ˢ Metric.closedBall 0 r)) +
        eLpNorm (SliceFrame.size B.frame.temporal) 2
          ((face B.phase v θ).restrict (Icc 0 S ×ˢ Metric.closedBall 0 r))) ≤
      ENNReal.ofReal (connectionConst r Λ A C * η) := by
  have hf : ∀ I, SmoothFunction (Time.Domain.closedInterval B.pos) Space (B.frame.spatial I) :=
    fun I => B.frame.conn_smooth _ _ _
  have hg : ∀ I, SmoothFunction (Time.Domain.closedInterval B.pos) Space (B.frame.temporal I) :=
    fun I => B.frame.conn_smooth _ _ _
  have hA : 0 ≤ A := zero_le_one.trans B.charts.one_le
  have hC : 0 ≤ C := zero_le_one.trans B.one_le_C
  have hΛ := B.Λ_pos
  have hη := B.eta_nonneg
  have hβ : 0 ≤ cutoffSlope r Λ := cutoffSlope_nonneg hr
  set V := 8*Λ^(3/2:ℝ)*(r+1)^3 with hV
  have hV0 : 0 ≤ V := by positivity
  have hq : 0 ≤ V^(1/4:ℝ) := Real.rpow_nonneg hV0 _
  have h1 : ∀ t ∈ Icc 0 S, eLpNorm (fun x => SliceFrame.size B.frame.spatial (t,x)) 2
      ((sectionArea B.phase t v θ).restrict (Metric.closedBall 0 r)) ≤
        ENNReal.ofReal (2*A^3*(C*η)) := fun t ht => by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (array_section B.charts hf ht ENNReal.ofReal_ne_top θ v (B.slice_norms ht).1
        (B.slice_norms ht).2.1)
  have h2 : ∀ t ∈ Icc 0 S, eLpNorm (fun x => SliceFrame.size B.frame.temporal (t,x)) 2
      ((sectionArea B.phase t v θ).restrict (Metric.closedBall 0 r)) ≤
        ENNReal.ofReal (2*A^3*(C*η*(1+(1+cutoffSlope r Λ)*V^(1/4:ℝ)))) := fun t ht => by
    refine (array_ball B.charts hg ht ENNReal.ofReal_ne_top θ v hr (B.slice_norms ht).2.2.1
      (B.slice_norms ht).2.2.2).trans_eq ?_
    rw [← hV,ENNReal.ofReal_rpow_of_nonneg hV0 (by norm_num),← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hβ,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add zero_le_one (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have h3 := bulk_le B.toBufferSlab (size_continuousOn hf) θ v h1
  have h4 := bulk_le B.toBufferSlab (size_continuousOn hg) θ v h2
  refine (add_le_add (iSup₂_le fun t ht => add_le_add (h1 t ht) (h2 t ht))
    (add_le_add h3 h4)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) hη)
  ring

/-- `st:fd093-1:connection`, the frame derivatives: `|∇E_i| ≤ |𝒜|` on the slab. -/
theorem frame_derivative {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (i : Fin 3)
    {b : Basis (Fin 3) ℝ Space} (hb : Observer.OrthoFrame (B.slab.slice p).toBilinForm b) :
    √(∑ j, B.slab.slice p
        (PhaseSlab.nabla B.slab hp (fun x => B.frame.E i (p.1,x)) p.2 (b j))
        (PhaseSlab.nabla B.slab hp (fun x => B.frame.E i (p.1,x)) p.2 (b j))) ≤
      SliceFrame.size B.frame.spatial p :=
  B.frame.nabla_le hp i hb

/-- The square sum of the three frame derivatives is at most `|𝒜|²`. -/
theorem frame_derivatives {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) {b : Basis (Fin 3) ℝ Space}
    (hb : Observer.OrthoFrame (B.slab.slice p).toBilinForm b) :
    ∑ i, ∑ j, B.slab.slice p
        (PhaseSlab.nabla B.slab hp (fun x => B.frame.E i (p.1,x)) p.2 (b j))
        (PhaseSlab.nabla B.slab hp (fun x => B.frame.E i (p.1,x)) p.2 (b j)) ≤
      SliceFrame.size B.frame.spatial p^2 :=
  B.frame.nabla_sum_le hp hb

end BufferInput
end Curvature.Optical.Buffer
