import Curvature.Optical.Buffer.Angular.FirstAngular

/-!
# The first angular estimate of a prepared face

For `st:fd093-1:first`. The two columns of a round orthonormal basis give the traces of
`∇A,d_ωχ,d_ωζ` with twice the constant M of the broad transfer theorem, and the comparison four
between the optical labels and the area gives the face and section norms.
-/

open Finset MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Cylinder (Base domain)
open FixedFace (FaceDirection TurnLength broad_transfer turnObserver turnObserver_continuousOn)
open PhaseSlab (planeBasis)
open Sharp (X)

/-- The constant `M(K,Λ)` of the broad transfer theorem. -/
def transferConst (K Λ : ℝ) : ℝ :=
  if h : 1 ≤ K ∧ 1 ≤ Λ then (broad_transfer K Λ h.1 h.2).choose else 1

theorem one_le_transferConst (K Λ : ℝ) : 1 ≤ transferConst K Λ := by
  unfold transferConst
  split_ifs with h
  · exact (broad_transfer K Λ h.1 h.2).choose_spec.1
  · exact le_rfl

/-- The entries `𝔠[e],d_ωχ[e],d_ωζ[e],𝐃W` of the second row of the broad transfer theorem. -/
theorem transfer_row {K Λ s h η : ℝ} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (I : FaceDirection K Λ s h η)
    (hc : I.capNorm ⊤ .p + (I.capNorm 2 .C + I.capNorm 2 .Z) ≤ ENNReal.ofReal (K*η)) :
    I.norm univ .S .C + (I.norm univ .S .DW + I.norm univ .S .chi + I.norm univ .S .zeta) ≤
      ENNReal.ofReal (transferConst K Λ*η) := by
  have h := ((broad_transfer K Λ hK hΛ).choose_spec.2 I hc univ).2.1
  rw [transferConst,dif_pos ⟨hK,hΛ⟩]
  refine le_trans ?_ h
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [add_right_comm _ (I.norm univ .S .Z),add_right_comm _ (I.norm univ .S .Z),
    add_right_comm _ (I.norm univ .S .Z)]
  refine le_trans (le_of_eq ?_) le_self_add
  ring

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ)

theorem chart_mem {z : Base} (hz : z ∈ Icc 0 F.S ×ˢ (univ : Set X)) :
    F.face.chart F.B z ∈ Icc 0 F.S ×ˢ (univ : Set Space) := ⟨hz.1,mem_univ _⟩

/-- Continuous fields on the slab are measurable on the face and continuous on the rays. -/
theorem face_continuous {G : ℝ × Space → ℝ≥0∞}
    (hG : ContinuousOn G (Icc 0 F.S ×ˢ (univ : Set Space))) :
    Measurable ((F.face.sheet F.B).restrict G) ∧
      ∀ y, ContinuousOn (fun t => G (F.face.chart F.B (t,y))) (Icc 0 F.S) := by
  refine ⟨(continuousOn_iff_continuous_restrict.mp
    (hG.mono fun p hp => ⟨hp.1,mem_univ _⟩)).measurable,fun y => ?_⟩
  have h : ContinuousOn (fun t => F.face.chart F.B (t,y)) (Icc 0 F.S) :=
    continuousOn_id.prodMk ((F.face.point_contDiffOn F.charts).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht,mem_univ _⟩)
  exact hG.comp h fun t ht => ⟨ht,mem_univ _⟩

/-- The signed face in the direction of a round basis vector. -/
def column (a : Fin 2) : FaceDirection K Λ F.S F.h F.η :=
  F.direction (planeBasis F.face.θ a) ((planeBasis F.face.θ).orthonormal.1 a)

/-- The trace of a field which is bounded by the sum of its two columns. -/
theorem normT_columns {G : ℝ × Space → ℝ≥0∞} {m : TurnLength}
    (hG : ∀ q ∈ Icc 0 F.S ×ˢ (univ : Set Space),
      G q ≤ ∑ a, ENNReal.ofReal ((F.column a).length m q)) :
    F.face.normT F.B G ≤ ∑ a, (F.column a).norm univ .S m := by
  let G₀ : ℝ × Space → ℝ≥0∞ := fun q => ∑ a, ENNReal.ofReal ((F.column a).length m q)
  let H (a : Fin 2) : Base → ℝ≥0∞ := univ.indicator ((F.column a).magnitude m)
  have h₀ : ∀ t ∈ Icc 0 F.S, ∀ y, G₀ (F.face.chart F.B (t,y)) = (H 0 + H 1) (t,-y) :=
      fun t ht y => by
    have hz : (t,-y) ∈ domain F.S := ⟨ht,mem_univ _⟩
    have h (a : Fin 2) : ENNReal.ofReal ((F.column a).length m (F.face.chart F.B (t,y))) =
        H a (t,-y) := by
      change _ = univ.indicator _ _
      rw [indicator_univ,FaceDirection.magnitude,indicator_of_mem hz]
      exact congrArg (fun q => ENNReal.ofReal ((F.column a).length m q)) (F.chart_eq _ _ ht y)
    change ∑ a, ENNReal.ofReal ((F.column a).length m (F.face.chart F.B (t,y))) = _
    rw [Fin.sum_univ_two,h 0,h 1]
    rfl
  have hm (a : Fin 2) : Measurable (H a) := ((F.column a).magnitude_measurable m).indicator .univ
  have h₁ : F.face.normT F.B G ≤ F.face.normT F.B G₀ :=
    ChartNorm.mono .S fun z hz => hG _ (F.chart_mem hz)
  refine h₁.trans ((Face.normT_reflect h₀ 1).trans_le
    ((ChartNorm.S.add_le (hm 0) (hm 1)).trans_eq ?_))
  rw [Fin.sum_univ_two]
  rfl

theorem columns_le {ℓ : planeAt F.face.θ → ℝ × Space → ℝ} {m : TurnLength}
    (h₀ : ∀ e p, 0 ≤ ℓ e p) (h : ∀ a, ∀ q : ℝ × Space, q.1 ∈ Icc 0 F.S →
      ℓ (planeBasis F.face.θ a) q ≤ (F.column a).length m q) :
    ∀ q ∈ Icc 0 F.S ×ˢ (univ : Set Space),
      F.face.columns ℓ q ≤ ∑ a, ENNReal.ofReal ((F.column a).length m q) := by
  intro q hq
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (F.column a).length_nonneg m q]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr
    ⟨sum_nonneg fun a _ => (F.column a).length_nonneg m q,?_⟩)
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  have h₁ := pow_le_pow_left₀ (h₀ (planeBasis F.face.θ 0) q) (h 0 q hq.1) 2
  have h₂ := pow_le_pow_left₀ (h₀ (planeBasis F.face.θ 1) q) (h 1 q hq.1) 2
  nlinarith [mul_nonneg ((F.column 0).length_nonneg m q) ((F.column 1).length_nonneg m q)]

theorem columns_continuous {ℓ : planeAt F.face.θ → ℝ × Space → ℝ}
    (h : ∀ a, ContinuousOn (ℓ (planeBasis F.face.θ a)) (Icc 0 F.S ×ˢ (univ : Set Space))) :
    ContinuousOn (F.face.columns ℓ) (Icc 0 F.S ×ˢ (univ : Set Space)) :=
  ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_finsetSum _ fun a _ => (h a).pow 2).sqrt

/-- `|∇(A[e])|` is continuous up to the caps. -/
theorem slopeA_continuous (e : planeAt F.face.θ) (he : ‖e‖ = 1) :
    ContinuousOn (F.face.slopeA F.B e) (Icc 0 F.S ×ˢ (univ : Set Space)) := by
  let I := F.direction e he
  have h₁ : ContinuousOn (fun q => (spatial.comp (I.DW q)).comp spatial)
      (Icc 0 F.S ×ˢ (univ : Set Space)) :=
    (continuousOn_const.clm_comp I.DW_continuousOn).clm_comp continuousOn_const
  refine (turnObserver_continuousOn (B := I.slab) h₁).congr fun q hq => ?_
  have h₂ : I.DW q = F.B.slab.cov q fun p => ((0:ℝ),F.face.A F.B p e) := F.DW_eq e he hq.1
  change _ = turnObserver F.broad.slab.product q ((spatial.comp (I.DW q)).comp spatial)
  rw [F.observer_same hq.1,h₂]
  refine congrArg (turnObserver F.B.slab q) (ContinuousLinearMap.ext fun X => ?_)
  change ((0:ℝ),PhaseSlab.covE F.B.slab q (fun p => F.face.A F.B p e) (0,X.2)) =
    ((0:ℝ),(F.B.slab.cov q (fun p => ((0:ℝ),F.face.A F.B p e)) (0,X.2)).2)
  rw [covE_snd hq.1]

theorem turnChi_continuous (e : planeAt F.face.θ) (he : ‖e‖ = 1) :
    ContinuousOn (F.face.turnChi F.B e) (Icc 0 F.S ×ˢ (univ : Set Space)) :=
  ((F.direction e he).length_continuousOn .chi).congr fun _ hq => F.turnChi_eq e he hq.1

theorem turnZeta_continuous (e : planeAt F.face.θ) (he : ‖e‖ = 1) :
    ContinuousOn (F.face.turnZeta F.B e) (Icc 0 F.S ×ˢ (univ : Set Space)) :=
  ((F.direction e he).length_continuousOn .zeta).congr fun _ hq => F.turnZeta_eq e he hq.1

/-- The three fields are continuous up to the caps. -/
theorem angularList_continuous (i : Fin 3) :
    ContinuousOn (F.face.angularList F.B i) (Icc 0 F.S ×ˢ (univ : Set Space)) := by
  have h (a : Fin 2) : ‖planeBasis F.face.θ a‖ = 1 := (planeBasis F.face.θ).orthonormal.1 a
  fin_cases i
  · exact F.columns_continuous fun a => F.slopeA_continuous _ (h a)
  · exact F.columns_continuous fun a => F.turnChi_continuous _ (h a)
  · exact F.columns_continuous fun a => F.turnZeta_continuous _ (h a)

/-- The estimates of `st:fd093-1:first` from the cap estimates of the signed faces. -/
theorem first_estimates (hc : ∀ (e : planeAt F.face.θ) (he : ‖e‖ = 1),
    (F.direction e he).capNorm ⊤ .p + ((F.direction e he).capNorm 2 .C +
      (F.direction e he).capNorm 2 .Z) ≤ ENNReal.ofReal (K*F.η)) :
    ∑ i, F.face.normT F.B (F.face.angularList F.B i) ≤
        ENNReal.ofReal (2*transferConst K Λ*F.η) ∧
    (∀ i, F.face.norm₂ F.B (F.face.angularList F.B i) +
        ⨆ t ∈ Icc 0 F.S, F.face.sectionNorm F.B (F.face.angularList F.B i) t ≤
      ENNReal.ofReal (8*transferConst K Λ*F.η)) ∧
    ∀ e : planeAt F.face.θ, ‖e‖ = 1 →
      F.face.normT F.B (fun p => ENNReal.ofReal (F.face.screenChi F.B e p)) +
          F.face.normT F.B (fun p => ENNReal.ofReal (F.face.screenA F.B e p)) ≤
        ENNReal.ofReal (transferConst K Λ*F.η) := by
  have hK := F.broad.one_le
  have hΛ := F.B.one_le_Λ
  have hM : 0 ≤ transferConst K Λ*F.η :=
    mul_nonneg (zero_le_one.trans (one_le_transferConst K Λ)) F.size.1.le
  have row (e : planeAt F.face.θ) (he : ‖e‖ = 1) := transfer_row hK hΛ (F.direction e he) (hc e he)
  have h₁ : F.face.normT F.B (F.face.columns (F.face.slopeA F.B)) ≤
      ∑ a, (F.column a).norm univ .S .DW :=
    F.normT_columns (F.columns_le (fun _ _ => sliceLength_nonneg _)
      fun a q hq => F.slopeA_le _ _ hq)
  have h₂ : F.face.normT F.B (F.face.columns (F.face.turnChi F.B)) ≤
      ∑ a, (F.column a).norm univ .S .chi :=
    F.normT_columns (F.columns_le (fun _ _ => PhaseSlab.size_nonneg _ _)
      fun a q hq => (F.turnChi_eq _ _ hq).le)
  have h₃ : F.face.normT F.B (F.face.columns (F.face.turnZeta F.B)) ≤
      ∑ a, (F.column a).norm univ .S .zeta :=
    F.normT_columns (F.columns_le (fun _ _ => PhaseSlab.size_nonneg _ _)
      fun a q hq => (F.turnZeta_eq _ _ hq).le)
  have total : ∑ i, F.face.normT F.B (F.face.angularList F.B i) ≤
      ENNReal.ofReal (2*transferConst K Λ*F.η) := by
    rw [Fin.sum_univ_three]
    refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
    rw [← sum_add_distrib,← sum_add_distrib]
    refine (sum_le_sum fun a _ => le_add_self.trans
      (row (planeBasis F.face.θ a) ((planeBasis F.face.θ).orthonormal.1 a))).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,
      ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
    rfl
  refine ⟨total,fun i => ?_,fun e he => ?_⟩
  · obtain ⟨hm,hr⟩ := F.face_continuous (F.angularList_continuous i)
    refine (F.face.norms_two F.charts hm hr).2.trans ((mul_le_mul_right
      ((single_le_sum (f := fun i => F.face.normT F.B (F.face.angularList F.B i))
        (fun _ _ => zero_le) (mem_univ i)).trans total) 4).trans_eq ?_)
    rw [show 8*transferConst K Λ*F.η = 4*(2*transferConst K Λ*F.η) by ring,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  · have g₁ : F.face.normT F.B (fun p => ENNReal.ofReal (F.face.screenChi F.B e p)) =
        (F.direction e he).norm univ .S .C :=
      (F.norm_direction e he fun q hq => congrArg ENNReal.ofReal (F.screenChi_eq e he hq.1)).1
    have g₂ : F.face.normT F.B (fun p => ENNReal.ofReal (F.face.screenA F.B e p)) ≤
        (F.direction e he).norm univ .S .DW :=
      (ChartNorm.mono .S fun z hz => ENNReal.ofReal_le_ofReal
        (F.screenA_le e he (F.chart_mem hz).1)).trans
          (F.norm_direction e he (m := .DW) fun _ _ => rfl).1.le
    rw [g₁]
    exact (add_le_add le_rfl (g₂.trans (le_self_add.trans le_self_add))).trans (row e he)

end SignedFace

/-- **Lemma** `st:fd093-1:first`, with the constant `M(K_b,Λ)` of the broad transfer theorem. -/
theorem AngularPrefix.first_derivatives {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Initial.Annulus.Parameters A} {P : AngularChoices p}
    {S h η : ℝ} (D : AngularPrefix P S h η) (f : Face) :
    ∑ i, f.normT D.buffer.toBufferSlab (f.angularList D.buffer.toBufferSlab i) ≤
        ENNReal.ofReal (2*transferConst P.Kb P.par.Λ*η) ∧
    (∀ i, f.norm₂ D.buffer.toBufferSlab (f.angularList D.buffer.toBufferSlab i) +
        ⨆ t ∈ Icc 0 S, f.sectionNorm D.buffer.toBufferSlab
          (f.angularList D.buffer.toBufferSlab i) t ≤
      ENNReal.ofReal (8*transferConst P.Kb P.par.Λ*η)) ∧
    ∀ e : planeAt f.θ, ‖e‖ = 1 →
      f.normT D.buffer.toBufferSlab
          (fun p => ENNReal.ofReal (f.screenChi D.buffer.toBufferSlab e p)) +
        f.normT D.buffer.toBufferSlab
          (fun p => ENNReal.ofReal (f.screenA D.buffer.toBufferSlab e p)) ≤
        ENNReal.ofReal (transferConst P.Kb P.par.Λ*η) :=
  (D.signed f).first_estimates fun e he => (D.angularCaps f.θ (-f.v) f.a e he).2

end Curvature.Optical.Buffer
