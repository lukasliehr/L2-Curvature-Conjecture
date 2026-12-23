import Curvature.Optical.Buffer.Angular.HessianNorm

/-!
# The angular derivative of the augmented normal on compact sections

Step 2 of `st:fd115-1:normal-derivatives`, conclusion. The ordinary and the first angular lemma
bound the rate `4|𝔞|+8|∇b|+4(|∇W_a|+|∇W_b|)` on all sections, the cap test bounds C at time zero,
and the lapse and the Gram form are within `128h ≤ 128K_bη` of their flat values. This gives
`X_ω(d_ωJ;K₂) ≤ C_Rη`.
-/

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (length₂ normalC normalE planeBasis)

/-- A column of `∇A` is bounded by the array. -/
theorem Face.slopeA_column_le (f : Face) {S Λ : ℝ} (B : BufferSlab S Λ) (i : Fin 2)
    (q : ℝ × Space) : ENNReal.ofReal (f.slopeA B (planeBasis f.θ i) q) ≤ f.angularList B 0 q := by
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  exact Finset.single_le_sum (f := fun a => f.slopeA B (planeBasis f.θ a) q ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The square-sum length of a two by two array is at most the sum of the lengths. -/
theorem length₂_le_sum {J : Time.Domain} {D : NormalSlab J Space Space} {q : ℝ × Space}
    (hq : q.1 ∈ J.carrier) {θ : Sphere} (B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] Space) :
    length₂ (D.slice q) B ≤
      ∑ i : Fin 2 × Fin 2, D.length q (B (planeBasis θ i.1) (planeBasis θ i.2)) := by
  have h₀ (i : Fin 2 × Fin 2) : 0 ≤ D.length q (B (planeBasis θ i.1) (planeBasis θ i.2)) :=
    Real.sqrt_nonneg _
  have h₁ : length₂ (D.slice q) B =
      √(∑ i : Fin 2 × Fin 2, D.length q (B (planeBasis θ i.1) (planeBasis θ i.2)) ^ 2) := by
    rw [length₂,Fintype.sum_prod_type]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      (Real.sq_sqrt (PhaseSlab.slice_nonneg (D := D) hq _)).symm)
  rw [h₁]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => h₀ i,
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => h₀ i⟩

namespace AngularPrefix

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
    (D : AngularPrefix P S h η)

include D in
theorem chart_size : 0 ≤ h ∧ h ≤ P.Kb*η := ⟨D.chart.1,D.chart.2.trans (min_le_left _ _)⟩

include D in
theorem outer_pos : 0 < radiusTwo 2 P.par.Λ P.R := D.buffer.input.radii_order.2.2.2

variable {Co : ℝ} (hCo : 0 ≤ Co)
    (hO : ∀ f : Face, f.ordinarySum D.buffer.toBufferSlab ≤ ENNReal.ofReal (Co*η))
include hCo hO

/-- The rate of the round Hessian is bounded on every face. -/
theorem rate_norm (f : Face) (i j : Fin 2) :
    f.norm₂ D.buffer.toBufferSlab (fun q => ENNReal.ofReal
      ((D.signed f).rateLength (planeBasis f.θ i) (planeBasis f.θ j) q)) ≤
        ENNReal.ofReal (16*(Co+8*transferConst P.Kb P.par.Λ)*η) := by
  set B := D.buffer.toBufferSlab with hB
  have hη := D.size.1.le
  have hM : 0 ≤ transferConst P.Kb P.par.Λ := zero_le_one.trans (one_le_transferConst _ _)
  have hb (a : Fin 2) : ‖planeBasis f.θ a‖ = 1 := (planeBasis f.θ).orthonormal.1 a
  have hm {G : ℝ × Space → ℝ} (hG : ContinuousOn G (Icc 0 S ×ˢ (univ : Set Space))) :
      Measurable ((f.sheet B).restrict fun q => ENNReal.ofReal (G q)) :=
    ((D.signed f).face_continuous (ENNReal.continuous_ofReal.comp_continuousOn hG)).1
  have hg {u : ℝ × Space → ℝ} (hu : ContDiffOn ℝ ∞ u (Icc 0 S ×ˢ (univ : Set Space))) :
      ContinuousOn (fun q => B.slab.length q (B.slab.grad q u)) (Icc 0 S ×ˢ univ) :=
    (B.pair_smooth (B.grad_contDiff hu) (B.grad_contDiff hu)).continuousOn.sqrt
  have hl : ContDiffOn ℝ ∞ B.phase.logn (Icc 0 S ×ˢ (univ : Set Space)) :=
    B.lapse_smooth.smooth.log fun q hq =>
      (lt_of_lt_of_le (by norm_num) (B.lapse q.1 hq.1 q.2).1).ne'
  refine f.norm₂_le_of_sections (hm ((D.signed f).rate_continuous (hb i) (hb j))) fun t ht => ?_
  let G : Fin 4 → ℝ × Space → ℝ≥0∞ := ![f.ordinary B .acc,f.ordinary B .gradb,
    fun q => ENNReal.ofReal (f.slopeA B (planeBasis f.θ i) q),
    fun q => ENNReal.ofReal (f.slopeA B (planeBasis f.θ j) q)]
  have hG : ∀ k ∈ Finset.univ, Measurable ((f.sheet B).restrict (G k)) := fun k _ => by
    fin_cases k
    · exact hm (hg hl)
    · exact hm (hg (lapse_contDiff B.phase f.θ))
    · exact hm ((D.signed f).slopeA_continuous _ (hb i))
    · exact hm ((D.signed f).slopeA_continuous _ (hb j))
  have h₁ := f.sectionPower_sum Finset.univ 8 hG (G := fun q => ENNReal.ofReal
    ((D.signed f).rateLength (planeBasis f.θ i) (planeBasis f.θ j) q)) (fun q _ => by
      have n₁ := ordinaryLength_nonneg B.phase f.θ .acc q
      have n₂ := ordinaryLength_nonneg B.phase f.θ .gradb q
      have n₃ (a : Fin 2) : 0 ≤ f.slopeA B (planeBasis f.θ a) q := sliceLength_nonneg _
      have e : ((8:ℝ≥0) : ℝ≥0∞) * ∑ k, G k q = ENNReal.ofReal (8 *
          (ordinaryLength B.phase f.θ .acc q + ordinaryLength B.phase f.θ .gradb q +
            f.slopeA B (planeBasis f.θ i) q + f.slopeA B (planeBasis f.θ j) q)) := by
        rw [Fin.sum_univ_four,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
          ENNReal.ofReal_add (add_nonneg (add_nonneg n₁ n₂) (n₃ i)) (n₃ j),
          ENNReal.ofReal_add (add_nonneg n₁ n₂) (n₃ i),
          ENNReal.ofReal_add n₁ n₂]
        rfl
      rw [e]
      refine ENNReal.ofReal_le_ofReal ?_
      change 4 * ordinaryLength B.phase f.θ .acc q + 8 * ordinaryLength B.phase f.θ .gradb q +
        4 * (f.slopeA B (planeBasis f.θ i) q + f.slopeA B (planeBasis f.θ j) q) ≤ _
      linarith [n₃ i,n₃ j]) one_le_two ht
  have h₂ (a : Fin 2) : f.sectionPower B 2 (fun q => ENNReal.ofReal
      (f.slopeA B (planeBasis f.θ a) q)) t ≤ ENNReal.ofReal (8*transferConst P.Kb P.par.Λ*η) := by
    refine le_trans ?_ (parts_le ((D.first_derivatives f).2.1 0)).2
    refine le_trans (eLpNorm_mono_enorm fun x => ?_) (le_iSup₂
      (f := fun t (_ : t ∈ Icc 0 S) => f.sectionNorm B (f.angularList B 0) t) t ht)
    exact f.slopeA_column_le B a (t,x)
  rw [Fin.sum_univ_four] at h₁
  refine h₁.trans ((mul_le_mul_right (add_le_add (add_le_add (add_le_add
    ((Face.derivative_le_sum 6 ht).trans (hO f)) ((Face.derivative_le_sum 3 ht).trans (hO f)))
      (h₂ i)) (h₂ j)) _).trans_eq ?_)
  have e₁ : ((8:ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 8 := (ENNReal.ofReal_ofNat 8).symm
  have k₁ : 0 ≤ Co*η := mul_nonneg hCo hη
  have k₂ : 0 ≤ 8*transferConst P.Kb P.par.Λ*η := by positivity
  rw [e₁,← ENNReal.ofReal_add k₁ k₁,← ENNReal.ofReal_add (by positivity) k₂,
    ← ENNReal.ofReal_add (by positivity) k₂,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- `‖1_{K₂}C‖_{L²(P_t)} ≤ C_Rη`. -/
theorem screen_norm (θ : Sphere) (v : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm ((closedBall (0:Space) (radiusTwo 2 P.par.Λ P.R)).indicator fun x =>
      ENNReal.ofReal (length₂ (D.buffer.slab.slice (t,x)) (normalC D.buffer.phase (t,x) θ))) 2
        (PhaseSlab.sectionArea D.buffer.phase t v θ) ≤
      ENNReal.ofReal (256*(P.capCost + 136*(128*P.Kb)*(8*√P.par.Λ*radiusTwo 2 P.par.Λ P.R) +
        16*(Co+8*transferConst P.Kb P.par.Λ))*η) := by
  set B := D.buffer.toBufferSlab with hB
  set r := radiusTwo 2 P.par.Λ P.R with hr
  have hη := D.size.1.le
  have hKb : 0 ≤ P.Kb := zero_le_one.trans P.one_le_Kb
  have hM : 0 ≤ transferConst P.Kb P.par.Λ := zero_le_one.trans (one_le_transferConst _ _)
  have hr₀ : 0 < r := D.outer_pos
  have hcap := P.cost_pos.le
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.time.1.le
  let f : Face := ⟨v,θ,planeBasis θ⟩
  let F := D.signed f
  have hb (a : Fin 2) : ‖planeBasis θ a‖ = 1 := (planeBasis θ).orthonormal.1 a
  have hκ : ∀ s ∈ Icc 0 S, ∀ x, ‖B.db (s,x) θ‖ ≤ 128*(P.Kb*η) := fun s hs x => by
    have h₁ := D.buffer.normalized.close s hs x θ
    have h₂ := B.gramDefect_nonneg (s,x) θ
    have h₃ := abs_nonneg (B.b (s,x) θ - 1)
    have h₄ := D.chart_size.2
    linarith
  have hs (i : Fin 2 × Fin 2) := F.screen_section (hb i.1) (hb i.2) (κ := 128*(P.Kb*η)) (r := r)
    (r₀ := P.capRadius) hκ hr₀.le (fun s hs => D.start_lt_capRadius hs)
    (C₀ := ENNReal.ofReal (P.capCost*η)) (C₁ := ENNReal.ofReal
      (16*(Co+8*transferConst P.Kb P.par.Λ)*η)) (by
        refine (eLpNorm_mono_enorm fun x => ?_).trans (D.start_normalC θ v)
        refine (enorm_eq_self _).trans_le (le_trans ?_
          (Real.enorm_eq_ofReal (PhaseSlab.length₂_nonneg _ _)).ge)
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
        have n (a c : Fin 2) : 0 ≤ B.slab.slice (0,x)
            (normalC B.phase (0,x) θ (planeBasis θ a) (planeBasis θ c))
            (normalC B.phase (0,x) θ (planeBasis θ a) (planeBasis θ c)) :=
          PhaseSlab.slice_nonneg (D := B.slab) (p := (0,x)) h0 _
        refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ c, B.slab.slice (0,x)
          (normalC B.phase (0,x) θ (planeBasis θ a) (planeBasis θ c))
          (normalC B.phase (0,x) θ (planeBasis θ a) (planeBasis θ c)))
            (fun a _ => Finset.sum_nonneg fun c _ => n a c) (Finset.mem_univ i.1))
        exact Finset.single_le_sum (f := fun c => B.slab.slice (0,x)
          (normalC B.phase (0,x) θ (planeBasis θ i.1) (planeBasis θ c))
          (normalC B.phase (0,x) θ (planeBasis θ i.1) (planeBasis θ c)))
            (fun c _ => n i.1 c) (Finset.mem_univ i.2)) (D.rate_norm hCo hO f i.1 i.2) ht
  let G : Fin 2 × Fin 2 → Space → ℝ≥0∞ := fun i => (closedBall (0:Space) r).indicator fun x =>
    ENNReal.ofReal (F.screenEntry (planeBasis θ i.1) (planeBasis θ i.2) (t,x))
  have hG (i : Fin 2 × Fin 2) : Measurable (G i) :=
    (ENNReal.continuous_ofReal.comp (slice_continuousOn (B.screen_continuous _ _)
      ht)).measurable.indicator isClosed_closedBall.measurableSet
  refine (power_sum_le one_le_two Finset.univ 1 (F := G) (fun i _ => (hG i).aemeasurable)
    (.of_forall fun x => ?_)).trans ?_
  · by_cases hx : x ∈ closedBall (0:Space) r
    · have e : ∑ i, G i x = ENNReal.ofReal (∑ i : Fin 2 × Fin 2,
          B.slab.length (t,x) (normalC B.phase (t,x) θ (planeBasis θ i.1) (planeBasis θ i.2))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => length_nonneg _ _ _]
        exact Finset.sum_congr rfl fun i _ => indicator_of_mem hx _
      rw [indicator_of_mem hx,e,ENNReal.coe_one,one_mul]
      exact ENNReal.ofReal_le_ofReal (length₂_le_sum (D := B.slab) (q := (t,x)) ht _)
    · rw [indicator_of_notMem hx]
      exact zero_le
  · rw [ENNReal.coe_one,one_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hs i).trans_eq ?_
    rw [show (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4 from rfl,nsmul_eq_mul,Nat.cast_ofNat,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← mul_assoc,
      show (4:ℝ≥0∞)*64 = ENNReal.ofReal 256 by rw [ENNReal.ofReal_ofNat]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

/-- `X_ω(d_ωJ;K₂) ≤ C_Rη`. -/
theorem turnJ_norm (θ : Sphere) :
    D.buffer.toBufferSlab.faceSectionNorm θ (fun q => ENNReal.ofReal
      (D.buffer.toBufferSlab.turnJ θ q)) D.outerCompact ≤
        ENNReal.ofReal (2*(256*(P.capCost +
          136*(128*P.Kb)*(8*√P.par.Λ*radiusTwo 2 P.par.Λ P.R) +
          16*(Co+8*transferConst P.Kb P.par.Λ)) +
            256*P.Kb*(8*√P.par.Λ*radiusTwo 2 P.par.Λ P.R))*η) := by
  set B := D.buffer.toBufferSlab with hB
  set r := radiusTwo 2 P.par.Λ P.R with hr
  have hη := D.size.1.le
  have hKb : 0 ≤ P.Kb := zero_le_one.trans P.one_le_Kb
  have hM : 0 ≤ transferConst P.Kb P.par.Λ := zero_le_one.trans (one_le_transferConst _ _)
  have hr₀ : 0 < r := D.outer_pos
  have hcap := P.cost_pos.le
  have hK : MeasurableSet D.outerCompact :=
    measurableSet_Icc.prod isClosed_closedBall.measurableSet
  refine (B.faceSectionNorm_le hK (fun q hq => ⟨hq.1,mem_univ _⟩)
    (ENNReal.continuous_ofReal.comp_continuousOn (B.turnJ_continuous θ)) fun v t ht => ?_).trans_eq
      (b := 2 * (ENNReal.ofReal (256*(P.capCost + 136*(128*P.Kb)*(8*√P.par.Λ*r) +
        16*(Co+8*transferConst P.Kb P.par.Λ))*η) + ENNReal.ofReal (256*(P.Kb*η)) *
          ENNReal.ofReal (8*√P.par.Λ*r))) ?_
  · let f : Face := ⟨v,θ,planeBasis θ⟩
    let g₁ : Space → ℝ≥0∞ := (closedBall (0:Space) r).indicator fun x =>
      ENNReal.ofReal (length₂ (B.slab.slice (t,x)) (normalC B.phase (t,x) θ))
    let g₂ : Space → ℝ≥0∞ := (closedBall (0:Space) r).indicator fun _ =>
      ENNReal.ofReal (256*(P.Kb*η))
    have hc : ContinuousOn (fun q => length₂ (B.slab.slice q) (normalC B.phase q θ))
        (Icc 0 S ×ˢ (univ : Set Space)) :=
      (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun c _ =>
        (B.pair_smooth (B.normalC_contDiff _ _) (B.normalC_contDiff _ _)).continuousOn).sqrt
    have h₁ : Measurable g₁ := (ENNReal.continuous_ofReal.comp
      (slice_continuousOn hc ht)).measurable.indicator isClosed_closedBall.measurableSet
    have h₂ : Measurable g₂ := measurable_const.indicator isClosed_closedBall.measurableSet
    have h₃ : eLpNorm (fun x => D.outerCompact.indicator
        (fun q => ENNReal.ofReal (B.turnJ θ q)) (t,x)) 2 (PhaseSlab.sectionArea B.phase t v θ) ≤
          eLpNorm (g₁+g₂) 2 (PhaseSlab.sectionArea B.phase t v θ) := by
      refine eLpNorm_mono_enorm fun x => ?_
      rw [enorm_eq_self,enorm_eq_self,Pi.add_apply]
      by_cases hx : x ∈ closedBall (0:Space) r
      · have e₁ : g₁ x = ENNReal.ofReal (length₂ (B.slab.slice (t,x)) (normalC B.phase (t,x) θ)) :=
          indicator_of_mem hx _
        have e₂ : g₂ x = ENNReal.ofReal (256*(P.Kb*η)) := indicator_of_mem hx _
        rw [indicator_of_mem (show (t,x) ∈ D.outerCompact from ⟨ht,hx⟩),e₁,e₂,
          ← ENNReal.ofReal_add (PhaseSlab.length₂_nonneg _ _) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((B.turnJ_le (p := (t,x)) ht).trans
          (add_le_add le_rfl ?_))
        have k₁ := D.buffer.normalized.close t ht x θ
        have k₂ := ContinuousLinearMap.opNorm_nonneg (B.db (t,x) θ)
        have k₃ := abs_nonneg (B.b (t,x) θ - 1)
        have k₄ := D.chart_size.2
        have k₅ := B.gramLength_le (t,x) θ
        linarith
      · rw [indicator_of_notMem fun h => hx h.2]
        exact zero_le
    refine h₃.trans ((eLpNorm_add_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable
      one_le_two).trans (add_le_add (D.screen_norm hCo hO θ v ht) ?_))
    exact f.ball_norm_le D.buffer.charts ht hr₀.le _
  · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

end AngularPrefix
end Curvature.Optical.Buffer
