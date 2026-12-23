import Curvature.Optical.Buffer.FaceNorms

/-!
# A second chart of one face and the area in a ball

For `st:fd093-1:face-chart`. A second chart with time vector `nL` has the trajectories of the
optical chart by uniqueness of the flow, so the essential time suprema agree and only
`dA₀ ≥ D⁻¹ dz` enters. The labels are Lipschitz with constant `A√Λ`, which encloses `P_t ∩ B_ℓ` in
a disc. The last results collect the lemma for the chart constant two.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer.Face

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label label_fst label_norm)
open Sharp (X time slab)
open scoped NormalFoliation

variable (f : Face) {S Λ A D : ℝ} {B : BufferSlab S Λ} {t : ℝ} {F : ℝ × Space → ℝ≥0∞}

/-- A second chart `(t,z) ↦ Z(t,z)` of the face by planar labels `z ∈ V`. It preserves time, carries
`∂_t` to `nL` and has `dA₀ ≥ D⁻¹ dz` on the initial cut. These are the properties of a smooth chart
of the whole face that the comparison uses. -/
structure SecondChart (B : BufferSlab S Λ) (V : Set X) (Z : ℝ × X → ℝ × Space) (D : ℝ) :
    Prop where
  measurable : MeasurableSet V
  continuous : ContinuousOn (fun z => (Z (0,z)).2) V
  time : ∀ t ∈ Icc 0 S, ∀ z ∈ V, (Z (t,z)).1 = t
  initial : ∀ z ∈ V, (Z (0,z)).2 ∈ f.cut B 0
  velocity : ∀ t ∈ Icc 0 S, ∀ z ∈ V, HasDerivWithinAt (fun s => Z (s,z))
    (B.slab.n (Z (t,z)) • B.phase.L (Z (t,z)) f.θ) (Icc 0 S) t
  density : (volume.restrict V).map (fun z => (Z (0,z)).2) ≤ ENNReal.ofReal D • f.area B 0

/-- A lower bound `D⁻¹` for the density of `dA₀` in z gives `dA₀ ≥ D⁻¹ dz`. -/
theorem density_lower {V : Set X} (hV : MeasurableSet V) {φ : X → Space}
    (hφ : AEMeasurable φ (volume.restrict V)) (hD : 0 < D) {J : X → ℝ≥0∞}
    (hJ : ∀ z ∈ V, (ENNReal.ofReal D)⁻¹ ≤ J z)
    (he : f.area B 0 = ((volume.restrict V).withDensity J).map φ) :
    (volume.restrict V).map φ ≤ ENNReal.ofReal D • f.area B 0 := by
  have h0 : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.mpr hD).ne'
  refine Measure.le_iff.mpr fun U hU => ?_
  have h1 := hφ.mono_ac (withDensity_absolutelyContinuous (volume.restrict V) J)
  rw [he,Measure.smul_apply,smul_eq_mul,Measure.map_apply_of_aemeasurable hφ hU,
    Measure.map_apply_of_aemeasurable h1 hU]
  have h2 : (ENNReal.ofReal D)⁻¹ • volume.restrict V ≤ (volume.restrict V).withDensity J := by
    rw [← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem hV).mono hJ)
  calc _ = ENNReal.ofReal D * ((ENNReal.ofReal D)⁻¹ * volume.restrict V (φ ⁻¹' U)) := by
        rw [← mul_assoc,ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top,one_mul]
    _ ≤ _ := mul_le_mul_right (h2 (φ ⁻¹' U)) _

variable (h : B.Charts A)
include h

/-- A curve with velocity nN from a point of the initial cut has a constant optical label. -/
theorem ray_unique {w : ℝ → Space} (h0 : w 0 ∈ f.cut B 0)
    (hw : ∀ t ∈ Icc 0 S, HasDerivWithinAt w (B.velocity f.θ (t,w t)) (Icc 0 S) t)
    (ht : t ∈ Icc 0 S) : w t = f.point B (t,f.labels B (0,w 0)) := by
  obtain ⟨Φ,_,hΦ,-,hX⟩ := h.flow f.θ
  have h1 := hΦ.unique (w 0) w rfl fun s hs => by
    rw [B.velocity_neg f.θ (p := (s,w s)) hs]
    exact hw s hs
  have h2 : f.point B (t,f.labels B (0,w 0)) = Φ (t,f.point B (0,f.labels B (0,w 0))) :=
    hX t ht _
  rw [h2,f.point_labels h (left_mem_Icc.mpr B.pos.le) h0]
  exact h1 ht

/-- The trajectories of the second chart are those of the optical chart. -/
theorem SecondChart.eq_chart {V : Set X} {Z : ℝ × X → ℝ × Space} (hZ : f.SecondChart B V Z D)
    (ht : t ∈ Icc 0 S) {z : X} (hz : z ∈ V) :
    Z (t,z) = f.chart B (t,f.labels B (0,(Z (0,z)).2)) := by
  refine Prod.ext (hZ.time t ht z hz) ?_
  refine f.ray_unique h (w := fun s => (Z (s,z)).2) (hZ.initial z hz) (fun s hs => ?_) ht
  have h1 := (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt s
    (hZ.velocity s hs z hz)
  have h2 : Z (s,z) = (s,(Z (s,z)).2) := Prod.ext (hZ.time s hs z hz) rfl
  have hp : (Z (s,z)).1 ∈ Icc 0 S := by rwa [hZ.time s hs z hz]
  rw [← PhaseSlab.ray_vector B.phase hp f.θ] at h1
  rw [← h2]
  exact h1

/-- `‖F‖_{L²_zL^∞_t} ≤ A√D ‖F‖_𝒯` for a second chart of the face. -/
theorem SecondChart.norm_le {V : Set X} {Z : ℝ × X → ℝ × Space} (hZ : f.SecondChart B V Z D)
    (hD : 0 ≤ D) (hF : Measurable ((f.sheet B).restrict F)) :
    (∫⁻ z in V, timeSup S (F ∘ Z) z ^ (2:ℝ)) ^ (1/2:ℝ) ≤
      ENNReal.ofReal (A * √D) * f.normT B F := by
  obtain ⟨G,hG,he⟩ := f.exists_pullback h hF
  have hA : 0 < A := zero_lt_one.trans_le h.one_le
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have hl : Continuous fun x => f.labels B (0,x) :=
    (f.labels_contDiffOn h).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun x => ⟨h0,mem_univ _⟩
  let k : Space → ℝ≥0∞ := fun x => timeSup S G (f.labels B (0,x)) ^ (2:ℝ)
  have hk : Measurable k := ((measurable_timeSup hG).comp hl.measurable).pow_const _
  have h1 : ∀ z ∈ V, timeSup S (F ∘ Z) z ^ (2:ℝ) = k (Z (0,z)).2 := fun z hz => by
    refine congrArg (· ^ (2:ℝ)) (essSup_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (congrArg F (hZ.eq_chart f h ht hz)).trans (he t ht _).symm
  have h2 (y : X) : timeSup S G y = timeSup S (F ∘ f.chart B) y := by
    refine essSup_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using he t ht y
  have h3 : ∫⁻ z in V, timeSup S (F ∘ Z) z ^ (2:ℝ) ≤
      ENNReal.ofReal (A * √D) ^ (2:ℝ) * ∫⁻ y, timeSup S (F ∘ f.chart B) y ^ (2:ℝ) := by
    rw [setLIntegral_congr_fun hZ.measurable h1]
    rw [← lintegral_map' hk.aemeasurable (hZ.continuous.aemeasurable hZ.measurable)]
    refine (lintegral_mono' hZ.density le_rfl).trans ?_
    rw [lintegral_smul_measure,smul_eq_mul,f.lintegral_area h h0 hk,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ (square_finite _)]
    refine lintegral_mono fun y => ?_
    change ENNReal.ofReal D * (_ * timeSup S G (f.labels B (0,f.point B (0,y))) ^ (2:ℝ)) ≤ _
    rw [f.labels_point h h0,h2,← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_mul hD,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.rpow_two,mul_pow,Real.sq_sqrt hD,mul_comm (A^2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (f.density_bounds h h0 y).2 hD)
  exact root_le h3

/-- The optical labels are Lipschitz on every slice with constant `A√Λ`. -/
theorem labels_sub_le (ht : t ∈ Icc 0 S) (x x' : Space) :
    ‖f.labels B (t,x) - f.labels B (t,x')‖ ≤ A * √Λ * ‖x - x'‖ := by
  refine le_trans ?_ (h.lipschitz ht f.θ x x')
  have h1 := label_norm f.a ((label f.a).symm (Ψ B.u t f.θ x - Ψ B.u t f.θ x'))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  have h2 : ((label f.a).symm (Ψ B.u t f.θ x - Ψ B.u t f.θ x')).2 =
      f.labels B (t,x) - f.labels B (t,x') := by
    rw [map_sub]
    rfl
  rw [h2] at h1
  have h3 : ‖f.labels B (t,x) - f.labels B (t,x')‖^2 ≤ ‖Ψ B.u t f.θ x - Ψ B.u t f.θ x'‖^2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h1.symm
  exact (le_abs_self _).trans
    (abs_le_of_sq_le_sq h3 (norm_nonneg (Ψ B.u t f.θ x - Ψ B.u t f.θ x')))

/-- `area(P_t ∩ B_ℓ) ≤ 4A⁴Λℓ²`. -/
theorem area_ball (ht : t ∈ Icc 0 S) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    f.area B t {x | ‖x‖ ≤ ℓ} ≤ ENNReal.ofReal (4 * A^4 * Λ * ℓ^2) := by
  have hA : 0 < A := zero_lt_one.trans_le h.one_le
  have hU : MeasurableSet {x : Space | ‖x‖ ≤ ℓ} := measurableSet_le measurable_norm measurable_const
  have hs : ∀ y : X, f.point B (t,y) ∈ {x : Space | ‖x‖ ≤ ℓ} →
      y ∈ Metric.closedBall (f.labels B (t,0)) (A * √Λ * ℓ) := fun y hy => by
    have h1 := f.labels_sub_le h ht (f.point B (t,y)) 0
    rw [f.labels_point h ht,sub_zero] at h1
    exact mem_closedBall_iff_norm.mpr
      (h1.trans (mul_le_mul_of_nonneg_left hy (mul_nonneg hA.le (Real.sqrt_nonneg _))))
  rw [← lintegral_indicator_one hU,f.lintegral_area h ht (measurable_one.indicator hU)]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (A^2) *
        (Metric.closedBall (f.labels B (t,0)) (A * √Λ * ℓ)).indicator 1 y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : f.point B (t,y) ∈ {x : Space | ‖x‖ ≤ ℓ}
        · rw [indicator_of_mem hy,indicator_of_mem (hs y hy)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (f.density_bounds h ht y).2) le_rfl
        · rw [indicator_of_notMem hy,mul_zero]
          exact bot_le
    _ = ENNReal.ofReal (A^2) * (ENNReal.ofReal (A * √Λ * ℓ) ^ 2 *
        ENNReal.ofReal Real.pi) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
          EuclideanSpace.volume_closedBall_fin_two]
    _ ≤ _ := by
        have hΛ : 0 ≤ Λ := B.Λ_pos.le
        rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow,mul_pow,Real.sq_sqrt hΛ]
        nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four
          (by positivity : 0 ≤ A^4 * Λ * ℓ^2)]

omit h

/-! ### The lemma for the chart constant two -/

/-- The signed optical data of `U = -u` on the open time interior of the buffer. -/
def signedData (B : BufferSlab S Λ) : Negative B.slab.ambient univ :=
  PhaseSlab.signed B.phase (mem_univ f.θ) B.vacuum B.maximal

/-- On the open time interior the screen fields of `U = -u`, `V = N` are those of the face. -/
theorem signedData_fields (B : BufferSlab S Λ)
    (q : times (Time.Domain.closedInterval B.pos) × Space) (Y Z : ℝ × Space) :
    letI := tangent_finite 𝓘(ℝ,ℝ × Space) q
    (f.signedData B).b q = B.b (slabPoint q) f.θ ∧
    (f.signedData B).V q = B.phase.N (slabPoint q) f.θ ∧
    ((f.signedData B).screen.fibre q).proj Y = B.phase.proj (slabPoint q) f.θ Y ∧
    bilinear ((f.signedData B).chi q) Y Z = f.chi B (slabPoint q) Y Z ∧
    bilinear ((f.signedData B).chiBar q) Y Z = PhaseSlab.chiB B.phase (slabPoint q) f.θ Y Z ∧
    Tensor.oneFormEquiv _ ((f.signedData B).zeta q) Y = f.zeta B (slabPoint q) Y ∧
    Tensor.oneFormEquiv _ ((f.signedData B).kappa q) Y = f.kappa B (slabPoint q) Y ∧
    Tensor.oneFormEquiv _ ((f.signedData B).v q) Y = f.aP B (slabPoint q) Y ∧
    Tensor.oneFormEquiv _ ((f.signedData B).kappaBar q) Y = f.kappaBar B (slabPoint q) Y ∧
    Tensor.oneFormEquiv _ ((f.signedData B).zetaBar q) Y =
      PhaseSlab.zetaB B.phase (slabPoint q) f.θ Y ∧
    Tensor.oneFormEquiv _ ((f.signedData B).xi q) Y =
      PhaseSlab.xiB B.phase (slabPoint q) f.θ Y ∧
    (f.signedData B).delta q = f.delta B (slabPoint q) ∧
    (f.signedData B).q q = f.aN B (slabPoint q) ∧ (f.signedData B).d q = f.d B (slabPoint q) :=
  have hθ := mem_univ f.θ
  ⟨PhaseSlab.signed_b _ hθ _ _ q,PhaseSlab.signed_V _ hθ _ _ q,PhaseSlab.signed_proj _ hθ _ _ q Y,
    PhaseSlab.signed_chi _ hθ _ _ q Y Z,PhaseSlab.signed_chiB _ hθ _ _ q Y Z,
    PhaseSlab.signed_zeta _ hθ _ _ q Y,PhaseSlab.signed_kappa _ hθ _ _ q Y,
    PhaseSlab.signed_v _ hθ _ _ q Y,PhaseSlab.signed_kappaBar _ hθ _ _ q Y,
    PhaseSlab.signed_zetaB _ hθ _ _ q Y,PhaseSlab.signed_xi _ hθ _ _ q Y,
    PhaseSlab.signed_delta _ hθ _ _ q,PhaseSlab.signed_q _ hθ _ _ q,PhaseSlab.signed_d _ hθ _ _ q⟩

/-- The relations between the coefficients of the phase setting and the fields of the face, up to
the included caps. -/
theorem screen_fields {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (Y : ℝ × Space) :
    PhaseSlab.zetaB B.phase p f.θ Y = -f.kappaBar B p Y ∧
    PhaseSlab.xiB B.phase p f.θ Y = f.kappa B p Y + f.aP B p Y - f.zeta B p Y ∧
    f.kappaBar B p Y = f.kappa B p Y - f.aP B p Y ∧ f.d B p = f.delta B p - f.aN B p :=
  ⟨PhaseSlab.zetaB_eq B.phase hp (mem_univ f.θ) Y,PhaseSlab.xiB_eq B.phase hp (mem_univ f.θ) Y,
    rfl,rfl⟩

variable (h₂ : B.Charts 2)
include h₂

/-- The bounds for the area density, `1/4 ≤ J_t ≤ 4`. -/
theorem density_two (ht : t ∈ Icc 0 S) (y : X) :
    1/4 ≤ f.density B (t,y) ∧ f.density B (t,y) ≤ 4 := by
  have h := f.density_bounds h₂ ht y
  norm_num at h ⊢
  exact h

/-- `‖F‖_{2,1} ≤ 2‖F‖₂` and `‖F‖₂ + sup_t ‖F‖_{L²(P_t)} ≤ 4‖F‖_𝒯`. -/
theorem norms_two (hF : Measurable ((f.sheet B).restrict F))
    (hc : ∀ y, ContinuousOn (fun t => F (f.chart B (t,y))) (Icc 0 S)) :
    f.norm₂₁ B F ≤ 2 * f.norm₂ B F ∧
      f.norm₂ B F + ⨆ t ∈ Icc 0 S, f.sectionNorm B F t ≤ 4 * f.normT B F := by
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h1 := f.norm₂₁_le h₂ hF
  have h3 := f.norm₂_le h₂ hF hc
  have h4 : ⨆ t ∈ Icc 0 S, f.sectionNorm B F t ≤ ENNReal.ofReal 2 * f.normT B F :=
    iSup₂_le fun t ht => f.sectionNorm_le h₂ hF hc ht
  rw [h2] at h1 h3 h4
  refine ⟨h1,(add_le_add h3 h4).trans_eq ?_⟩
  rw [← add_mul]
  norm_num

/-- `‖F‖_{L²_zL^∞_t} ≤ 2√D ‖F‖_𝒯` for a second chart. -/
theorem second_two (hD : 1 ≤ D) (hF : Measurable ((f.sheet B).restrict F)) {V : Set X}
    {Z : ℝ × X → ℝ × Space} (hZ : f.SecondChart B V Z D) :
    (∫⁻ z in V, timeSup S (F ∘ Z) z ^ (2:ℝ)) ^ (1/2:ℝ) ≤
      ENNReal.ofReal (2 * √D) * f.normT B F :=
  hZ.norm_le f h₂ (zero_le_one.trans hD) hF

/-- `area(P_t ∩ B_ℓ) ≤ 64Λℓ²`. -/
theorem area_two (ht : t ∈ Icc 0 S) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    f.area B t {x | ‖x‖ ≤ ℓ} ≤ ENNReal.ofReal (64 * Λ * ℓ^2) := by
  refine (f.area_ball h₂ ht hℓ).trans_eq (congrArg ENNReal.ofReal ?_)
  norm_num

end Curvature.Optical.Buffer.Face
