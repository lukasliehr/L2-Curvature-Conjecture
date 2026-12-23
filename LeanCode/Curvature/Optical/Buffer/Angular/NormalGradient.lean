import Curvature.Optical.Buffer.Angular.NormalTurn

/-!
# The spatial derivative of the augmented normal in the prepared frame

Step 3 of `st:fd115-1:normal-derivatives`. The entry `g(Je_k,E_i)` is a combination of
`g(W_a,E_i)` and `g(N,E_i)` with constant coefficients at most one. Metricity bounds the gradient of
`g(Y,Z)` by `|∇Y||Z|+|Y||∇Z|`, and `|∇E_i| ≤ |𝒜|`. The first angular lemma, the ordinary lemma and
the connection trace bound the norms in `L²(P_t)`.
-/

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Initial.CapArea (project)
open Initial.Coercivity (project_apply)
open PhaseSlab (covE planeBasis)
open Slab (side)

section Slice

variable {J : Time.Domain} {D : NormalSlab J Space Space} {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- `|∇g(Y,Z)| ≤ |∇Y||Z|+|Y||∇Z|` for spatial fields. -/
theorem pair_gradient_le {Y Z : ℝ × Space → Space} (hY : SmoothVector J fun q => ((0:ℝ),Y q))
    (hZ : SmoothVector J fun q => ((0:ℝ),Z q)) :
    D.length p (D.grad p fun q => D.slice q (Y q) (Z q)) ≤
      sliceLength D p ((covE D p Y).comp (.inr ℝ ℝ Space)) * D.length p (Z p) +
        D.length p (Y p) * sliceLength D p ((covE D p Z).comp (.inr ℝ ℝ Space)) := by
  set f : ℝ × Space → ℝ := fun q => D.slice q (Y q) (Z q) with hf
  set V := D.grad p f with hV
  have e : f = fun q => D.metric q ((0:ℝ),Y q) ((0:ℝ),Z q) := funext fun q => by
    rw [PhaseSlab.metric_slice,mul_zero,zero_add]
  have hs : SmoothFunction J Space f := by
    rw [e]
    exact function_of_contDiff (((metric_contDiff D).clm_apply (vector_contDiff hY)).clm_apply
      (vector_contDiff hZ))
  have h₀ : 0 ≤ D.length p V := Real.sqrt_nonneg _
  have hq : D.length p V ^ 2 = D.slice p V V := Real.sq_sqrt (PhaseSlab.slice_nonneg hp V)
  have h₁ : D.slice p V V = D.slice p (covE D p Y ((0:ℝ),V)) (Z p) +
      D.slice p (Y p) (covE D p Z ((0:ℝ),V)) := by
    have h₂ : D.slice p V V = diff J f p ((0:ℝ),V) :=
      (D.grad_pair hp f V).trans (PhaseSlab.diff_slice hs hp D V).symm
    rw [h₂,e]
    refine (D.metric_rule hY hZ hp ((0:ℝ),V)).trans ?_
    rw [PhaseSlab.metric_slice,PhaseSlab.metric_slice,covE_snd hp,covE_snd hp,mul_zero,mul_zero,
      zero_mul,zero_add,zero_add]
  have k₁ := (slice_abs_le (D := D) hp (covE D p Y ((0:ℝ),V)) (Z p)).trans
    (mul_le_mul_of_nonneg_right (sliceLength_apply (D := D) hp
      ((covE D p Y).comp (.inr ℝ ℝ Space)) V) (Real.sqrt_nonneg _))
  have k₂ := (slice_abs_le (D := D) hp (Y p) (covE D p Z ((0:ℝ),V))).trans
    (mul_le_mul_of_nonneg_left (sliceLength_apply (D := D) hp
      ((covE D p Z).comp (.inr ℝ ℝ Space)) V) (Real.sqrt_nonneg _))
  have n₁ : 0 ≤ sliceLength D p ((covE D p Y).comp (.inr ℝ ℝ Space)) := sliceLength_nonneg _
  have n₂ : 0 ≤ sliceLength D p ((covE D p Z).comp (.inr ℝ ℝ Space)) := sliceLength_nonneg _
  have n₃ : 0 ≤ D.length p (Z p) := Real.sqrt_nonneg _
  have n₄ : 0 ≤ D.length p (Y p) := Real.sqrt_nonneg _
  rcases h₀.eq_or_lt with h | h
  · rw [← h]
    positivity
  · refine le_of_mul_le_mul_right ?_ h
    rw [← sq,hq,h₁]
    refine (add_le_add ((le_abs_self _).trans k₁) ((le_abs_self _).trans k₂)).trans_eq ?_
    ring

/-- The slice gradient of a combination with constant coefficients at most one. -/
theorem gradient_combination {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1)
    {f : ι → ℝ × Space → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (side J.carrier Space)) :
    D.length p (D.grad p fun q => ∑ i, a i * f i q) ≤ ∑ i, D.length p (D.grad p (f i)) := by
  have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have h₁ : D.grad p (fun q => ∑ i, a i * f i q) = ∑ i, a i • D.grad p (f i) := by
    have hd : diff (E := Space) J (fun q => ∑ i, a i * f i q) p =
        ∑ i, a i • diff (E := Space) J (f i) p := by
      have h := HasFDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
        ((((hf i) p hq).differentiableWithinAt (by simp)).hasFDerivWithinAt).const_mul (a i)
      exact h.fderivWithin (side_unique J p hq)
    have hs : SmoothFunction J Space fun q => ∑ i, a i * f i q :=
      function_of_contDiff (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hf i))
    rw [PositivePhase.grad_diff (D := D) hs hp,hd,ContinuousLinearMap.finsetSum_comp,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smul_comp,map_smul,PositivePhase.grad_diff (D := D)
      (function_of_contDiff (hf i)) hp]
  have h₂ : ∀ s : Finset ι, D.length p (∑ i ∈ s, a i • D.grad p (f i)) ≤
      ∑ i ∈ s, D.length p (D.grad p (f i)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty,length_eq_sqrt,map_zero,Real.sqrt_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      refine (PhaseSlab.length_add_le hp _ _).trans (add_le_add ?_ ih)
      rw [PhaseSlab.length_smul]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (ha i)
  rw [h₁]
  exact h₂ _

end Slice

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) {θ : Sphere} {p : ℝ × Space}

/-- The projections of the Cartesian basis in the round basis. -/
theorem project_single (θ : Sphere) (k : Fin 3) : project θ (EuclideanSpace.single k 1) =
    ∑ a, (planeBasis θ a).val k • planeBasis θ a := by
  rw [← (planeBasis θ).sum_repr' (project θ (EuclideanSpace.single k 1))]
  refine Finset.sum_congr rfl fun a _ => congrArg (· • planeBasis θ a) ?_
  change ⟪(planeBasis θ a).val,(project θ (EuclideanSpace.single k 1)).val⟫ = _
  rw [project_apply,inner_sub_right,real_inner_smul_right,
    real_inner_comm (θ.val) (planeBasis θ a).val,PhaseSlab.plane_orthogonal,mul_zero,sub_zero,
    EuclideanSpace.inner_single_right]
  simp

/-- The coefficients of `Je_k` in the fields `W_0,W_1,N`. -/
def columnCoef (θ : Sphere) (k : Fin 3) : Fin 3 → ℝ :=
  ![(planeBasis θ 0).val k,(planeBasis θ 1).val k,θ.val k]

/-- The products of `W_0,W_1,N` with a frame field. -/
def columnPair (F : SliceFrame B.slab) (θ : Sphere) (i : Fin 3) : Fin 3 → ℝ × Space → ℝ :=
  ![fun q => B.slab.slice q (B.dN q θ (planeBasis θ 0)) (F.E i q),
    fun q => B.slab.slice q (B.dN q θ (planeBasis θ 1)) (F.E i q),
    fun q => B.slab.slice q (B.N q θ) (F.E i q)]

theorem columnCoef_le (θ : Sphere) (k j : Fin 3) : |columnCoef θ k j| ≤ 1 := by
  have h (v : Space) (hv : ‖v‖ = 1) : |v k| ≤ 1 :=
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le v k).trans_eq hv)
  fin_cases j
  · exact h _ ((planeBasis θ).orthonormal.1 0)
  · exact h _ ((planeBasis θ).orthonormal.1 1)
  · exact h _ (norm_eq_of_mem_sphere θ)

theorem frameEntry_eq (F : SliceFrame B.slab) (θ : Sphere) (i k : Fin 3) :
    B.frameEntry F θ i k = fun q => ∑ j, columnCoef θ k j * B.columnPair F θ i j q :=
  funext fun q => by
    have h : ⟪(θ : Space),EuclideanSpace.single k 1⟫ = θ.val k := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [frameEntry,B.normalColumn_apply,project_single,h,Fin.sum_univ_two,Fin.sum_univ_three]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    rfl

theorem columnPair_contDiff (F : SliceFrame B.slab) (θ : Sphere) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (B.columnPair F θ i j) (Icc 0 S ×ˢ (univ : Set Space)) := by
  fin_cases j
  · exact B.pair_smooth (B.dN_contDiff _) (B.frame_contDiff F i)
  · exact B.pair_smooth (B.dN_contDiff _) (B.frame_contDiff F i)
  · exact B.pair_smooth B.normal_contDiff (B.frame_contDiff F i)

theorem spatial_vector {Y : ℝ × Space → Space}
    (hY : ContDiffOn ℝ ∞ Y (Icc 0 S ×ˢ (univ : Set Space))) :
    SmoothVector (Time.Domain.closedInterval B.pos) fun q => ((0:ℝ),Y q) :=
  vector_of_contDiff (contDiffOn_const.prodMk hY)

/-- `|∇(J)_fr| ≤ 3(|∇W_0|+|∇W_1|+|∇N|+5|𝒜|)`. -/
theorem slopeJ_le (h₂ : B.Charts 2) (F : SliceFrame B.slab) (hp : p.1 ∈ Icc 0 S) {v : ℝ} :
    B.slopeJ F θ p ≤ 3 * ((⟨v,θ,planeBasis θ⟩ : Face).slopeA B (planeBasis θ 0) p +
      (⟨v,θ,planeBasis θ⟩ : Face).slopeA B (planeBasis θ 1) p +
        ordinaryLength B.phase θ .gradN p + 5 * SliceFrame.size F.spatial p) := by
  let f : Face := ⟨v,θ,planeBasis θ⟩
  have hb (a : Fin 2) : ‖planeBasis θ a‖ = 1 := (planeBasis θ).orthonormal.1 a
  have hA : 0 ≤ SliceFrame.size F.spatial p := Real.sqrt_nonneg _
  have hE (i : Fin 3) := SliceFrame.sliceLength_le (D := B.slab) hp F i
  have hE₁ (i : Fin 3) := SliceFrame.length_one (D := B.slab) hp F i
  have n₀ (a : Fin 2) : 0 ≤ f.slopeA B (planeBasis θ a) p := sliceLength_nonneg _
  have n₁ : 0 ≤ ordinaryLength B.phase θ .gradN p := ordinaryLength_nonneg B.phase θ .gradN p
  have hW (i : Fin 3) (a : Fin 2) : B.slab.length p (B.slab.grad p fun q =>
      B.slab.slice q (B.dN q θ (planeBasis θ a)) (F.E i q)) ≤
        f.slopeA B (planeBasis θ a) p + 2 * SliceFrame.size F.spatial p := by
    refine (pair_gradient_le (D := B.slab) hp (B.spatial_vector (B.dN_contDiff (planeBasis θ a)))
      (F.smooth i)).trans ?_
    rw [hE₁ i,mul_one]
    exact add_le_add le_rfl (mul_le_mul (B.column_length_le h₂ hp (hb a)) (hE i)
      (sliceLength_nonneg _) zero_le_two)
  have hN (i : Fin 3) : B.slab.length p (B.slab.grad p fun q =>
      B.slab.slice q (B.N q θ) (F.E i q)) ≤
        ordinaryLength B.phase θ .gradN p + SliceFrame.size F.spatial p := by
    refine (pair_gradient_le (D := B.slab) hp (B.spatial_vector (B.normal_contDiff (θ := θ)))
      (F.smooth i)).trans ?_
    rw [hE₁ i,mul_one]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_of_eq (normal_length_one hp))
      (sliceLength_nonneg _)).trans ?_)
    rw [one_mul]
    exact hE i
  set M := f.slopeA B (planeBasis θ 0) p + f.slopeA B (planeBasis θ 1) p +
    ordinaryLength B.phase θ .gradN p + 5 * SliceFrame.size F.spatial p with hM
  have hM₀ : 0 ≤ M := add_nonneg (add_nonneg (add_nonneg (n₀ 0) (n₀ 1)) n₁)
    (mul_nonneg (by norm_num) hA)
  have h (i : Fin 3 × Fin 3) :
      B.slab.length p (B.slab.grad p (B.frameEntry F θ i.1 i.2)) ≤ M := by
    rw [B.frameEntry_eq F θ]
    refine (gradient_combination (D := B.slab) hp (columnCoef_le θ i.2)
      (B.columnPair_contDiff F θ i.1)).trans ?_
    rw [Fin.sum_univ_three]
    refine (add_le_add (add_le_add (hW i.1 0) (hW i.1 1)) (hN i.1)).trans_eq ?_
    rw [hM]
    ring
  refine (sq_le_sq₀ (B.arrayLength_nonneg p _) (mul_nonneg (by norm_num) hM₀)).mp ?_
  rw [B.arrayLength_sq hp]
  have h₁ (i : Fin 3 × Fin 3) : B.slab.slice p (B.slab.grad p (B.frameEntry F θ i.1 i.2))
      (B.slab.grad p (B.frameEntry F θ i.1 i.2)) ≤ M ^ 2 := by
    rw [← Real.sq_sqrt (PhaseSlab.slice_nonneg (D := B.slab) hp _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2
  refine (Finset.sum_le_sum fun i _ => h₁ i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end BufferSlab

/-- The section norms of the connection are controlled by one numerical constant. -/
theorem exists_connection_sections : ∃ C : ℝ, 0 < C ∧
    ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
      {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
      (D : AngularPrefix P S h η) (f : Face), ∀ t ∈ Icc 0 S,
        f.sectionPower D.buffer.toBufferSlab 2
          (fun q => ENNReal.ofReal (SliceFrame.size D.buffer.frame.spatial q)) t ≤
            ENNReal.ofReal (C*η) := by
  obtain ⟨C,hC₀,hC⟩ := exists_connection_trace
  refine ⟨C,hC₀,fun {c A p P S h η} D f t ht => ?_⟩
  refine (eLpNorm_congr_enorm_ae (.of_forall fun x => ?_)).trans_le
    (parts_le (hC D.buffer.input f t ht)).1
  exact (enorm_eq_self _).trans (Real.enorm_eq_ofReal (Real.sqrt_nonneg _)).symm

/-- `X_ω(∇(J_ω)_fr) ≤ C_Rη`. -/
theorem AngularPrefix.slopeJ_norm {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Initial.Annulus.Parameters A} {P : AngularChoices p}
    {S h η : ℝ} (D : AngularPrefix P S h η) {Co Cc : ℝ} (hCo : 0 ≤ Co) (hCc : 0 ≤ Cc)
    (hO : ∀ f : Face, f.ordinarySum D.buffer.toBufferSlab ≤ ENNReal.ofReal (Co*η))
    (hA : ∀ f : Face, ∀ t ∈ Icc 0 S, f.sectionPower D.buffer.toBufferSlab 2
      (fun q => ENNReal.ofReal (SliceFrame.size D.buffer.frame.spatial q)) t ≤
        ENNReal.ofReal (Cc*η)) (θ : Sphere) :
    D.buffer.toBufferSlab.faceSectionNorm θ (fun q => ENNReal.ofReal
      (D.buffer.toBufferSlab.slopeJ D.buffer.frame θ q)) (Icc 0 S ×ˢ univ) ≤
        ENNReal.ofReal (2*(15*(16*transferConst P.Kb P.par.Λ + 4*Co + Cc))*η) := by
  set B := D.buffer.toBufferSlab with hB
  have hη := D.size.1.le
  have hM : 0 ≤ transferConst P.Kb P.par.Λ := zero_le_one.trans (one_le_transferConst _ _)
  refine (B.faceSectionNorm_le (measurableSet_Icc.prod .univ) (fun q hq => hq)
    (ENNReal.continuous_ofReal.comp_continuousOn (B.slopeJ_continuous D.buffer.frame θ))
      (C := ENNReal.ofReal (15*(16*transferConst P.Kb P.par.Λ + 4*Co + Cc)*η))
        fun v t ht => ?_).trans_eq ?_
  · let f : Face := ⟨v,θ,planeBasis θ⟩
    have hb (a : Fin 2) : ‖planeBasis θ a‖ = 1 := (planeBasis θ).orthonormal.1 a
    have hm (a : Fin 2) : Measurable ((f.sheet B).restrict fun q =>
        ENNReal.ofReal (f.slopeA B (planeBasis θ a) q)) :=
      ((D.signed f).face_continuous (ENNReal.continuous_ofReal.comp_continuousOn
        ((D.signed f).slopeA_continuous _ (hb a)))).1
    let G : Fin 7 → ℝ × Space → ℝ≥0∞ := ![fun q => ENNReal.ofReal (f.slopeA B (planeBasis θ 0) q),
      fun q => ENNReal.ofReal (f.slopeA B (planeBasis θ 1) q),f.ordinary B .chi,f.ordinary B .kP,
      f.ordinary B .kappa,f.ordinary B .zeta,
      fun q => ENNReal.ofReal (SliceFrame.size D.buffer.frame.spatial q)]
    have hG : ∀ k ∈ Finset.univ, Measurable ((f.sheet B).restrict (G k)) := fun k _ => by
      fin_cases k
      · exact hm 0
      · exact hm 1
      · exact SignedFace.tame_first 0 (D.signed f)
      · exact SignedFace.tame_first 6 (D.signed f)
      · exact SignedFace.tame_first 2 (D.signed f)
      · exact SignedFace.tame_first 1 (D.signed f)
      · exact connection_measurable D.buffer.frame f
    have h₁ := f.sectionPower_sum Finset.univ 15 hG (G := fun q => ENNReal.ofReal
      (B.slopeJ D.buffer.frame θ q)) (fun q hq => by
        have k₀ := B.slopeJ_le (θ := θ) D.buffer.charts D.buffer.frame hq.1 (v := v)
        have k₁ : ordinaryLength B.phase θ .gradN q ≤ ordinaryLength B.phase θ .chi q +
          ordinaryLength B.phase θ .kP q + (ordinaryLength B.phase θ .kappa q +
            ordinaryLength B.phase θ .zeta q) := gradN_le B.phase θ hq.1
        have n₁ := ordinaryLength_nonneg B.phase θ .chi q
        have n₂ := ordinaryLength_nonneg B.phase θ .kP q
        have n₃ := ordinaryLength_nonneg B.phase θ .kappa q
        have n₄ := ordinaryLength_nonneg B.phase θ .zeta q
        have n₅ (a : Fin 2) : 0 ≤ f.slopeA B (planeBasis θ a) q := sliceLength_nonneg _
        have n₆ : 0 ≤ SliceFrame.size D.buffer.frame.spatial q := Real.sqrt_nonneg _
        have g₁ := add_nonneg (n₅ 0) (n₅ 1)
        have g₂ := add_nonneg g₁ n₁
        have g₃ := add_nonneg g₂ n₂
        have g₄ := add_nonneg g₃ n₃
        have g₅ := add_nonneg g₄ n₄
        have e : ((15:ℝ≥0) : ℝ≥0∞) * ∑ k, G k q = ENNReal.ofReal (15*(
            f.slopeA B (planeBasis θ 0) q + f.slopeA B (planeBasis θ 1) q +
              ordinaryLength B.phase θ .chi q + ordinaryLength B.phase θ .kP q +
                ordinaryLength B.phase θ .kappa q + ordinaryLength B.phase θ .zeta q +
                  SliceFrame.size D.buffer.frame.spatial q)) := by
          rw [Fin.sum_univ_seven,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
            ENNReal.ofReal_add g₅ n₆,ENNReal.ofReal_add g₄ n₄,ENNReal.ofReal_add g₃ n₃,
            ENNReal.ofReal_add g₂ n₂,ENNReal.ofReal_add g₁ n₁,ENNReal.ofReal_add (n₅ 0) (n₅ 1)]
          rfl
        rw [e]
        refine ENNReal.ofReal_le_ofReal (k₀.trans ?_)
        change 3 * (f.slopeA B (planeBasis θ 0) q + f.slopeA B (planeBasis θ 1) q + _ + _) ≤ _
        linarith [n₅ 0,n₅ 1]) one_le_two ht
    have h₂ (a : Fin 2) : f.sectionPower B 2 (fun q => ENNReal.ofReal
        (f.slopeA B (planeBasis θ a) q)) t ≤ ENNReal.ofReal (8*transferConst P.Kb P.par.Λ*η) := by
      refine le_trans ?_ (parts_le ((D.first_derivatives f).2.1 0)).2
      refine le_trans (eLpNorm_mono_enorm fun x => ?_) (le_iSup₂
        (f := fun t (_ : t ∈ Icc 0 S) => f.sectionNorm B (f.angularList B 0) t) t ht)
      exact f.slopeA_column_le B a (t,x)
    have h₃ (i : Fin 10) : f.sectionPower B 2 (f.ordinary B (fieldList i)) t ≤
        ENNReal.ofReal (Co*η) := (parts_le (Face.field_le_sum i ht)).1.trans (hO f)
    have h₄ : eLpNorm (fun x => (Icc 0 S ×ˢ (univ : Set Space)).indicator
        (fun q => ENNReal.ofReal (B.slopeJ D.buffer.frame θ q)) (t,x)) 2
          (PhaseSlab.sectionArea B.phase t v θ) =
        f.sectionPower B 2 (fun q => ENNReal.ofReal (B.slopeJ D.buffer.frame θ q)) t :=
      congrArg (fun g => eLpNorm g 2 (PhaseSlab.sectionArea B.phase t v θ))
        (funext fun x => indicator_of_mem (show (t,x) ∈ Icc 0 S ×ˢ (univ : Set Space) from
          ⟨ht,mem_univ x⟩) _)
    rw [Fin.sum_univ_seven] at h₁
    refine h₄.trans_le (h₁.trans ((mul_le_mul_right (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add (add_le_add (h₂ 0) (h₂ 1)) (h₃ 0)) (h₃ 1)) (h₃ 3)) (h₃ 2))
        (hA f t ht)) _).trans_eq ?_))
    have e₁ : ((15:ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 15 := (ENNReal.ofReal_ofNat 15).symm
    have k₁ : 0 ≤ Co*η := mul_nonneg hCo hη
    have k₂ : 0 ≤ 8*transferConst P.Kb P.par.Λ*η := by positivity
    have k₃ : 0 ≤ Cc*η := mul_nonneg hCc hη
    rw [e₁,← ENNReal.ofReal_add k₂ k₂,← ENNReal.ofReal_add (by positivity) k₁,
      ← ENNReal.ofReal_add (by positivity) k₁,← ENNReal.ofReal_add (by positivity) k₁,
      ← ENNReal.ofReal_add (by positivity) k₁,← ENNReal.ofReal_add (by positivity) k₃,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

/-- **Lemma** `st:fd115-1:normal-derivatives`. The constant C is `√5`, for the chart constant two of
the prepared buffer. The constant `C_R` depends on the fixed choices of the common input, `R_*`
included, and is chosen before the prefix and the angle. The entries are those of J in the prepared
frame and the Cartesian input basis, with the gradient of each scalar entry, and `K₂` is the
compact set of the buffer. -/
theorem AngularPrefix.normal_derivatives {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Initial.Annulus.Parameters A} (P : AngularChoices p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S h η : ℝ} (D : AngularPrefix P S h η) (θ : Sphere),
      BufferSlab.slabSup (S := S) (D.buffer.toBufferSlab.lengthJ θ) ≤ ENNReal.ofReal √5 ∧
      D.buffer.toBufferSlab.faceSectionNorm θ (fun q => ENNReal.ofReal
          (D.buffer.toBufferSlab.slopeJ D.buffer.frame θ q)) (Icc 0 S ×ˢ univ) +
        D.buffer.toBufferSlab.faceSectionNorm θ (fun q => ENNReal.ofReal
          (D.buffer.toBufferSlab.turnJ θ q)) D.outerCompact ≤ ENNReal.ofReal (C*η) := by
  obtain ⟨Co,hCo,hO⟩ := AngularPrefix.ordinary_derivatives
  obtain ⟨Cc,hCc,hA⟩ := exists_connection_sections
  have hM : 0 ≤ transferConst P.Kb P.par.Λ := zero_le_one.trans (one_le_transferConst _ _)
  have hKb : 0 ≤ P.Kb := zero_le_one.trans P.one_le_Kb
  have h₁ := hCo P.Kb P.par.Λ
  have hcap := P.cost_pos
  set M := transferConst P.Kb P.par.Λ
  set r := 8*√P.par.Λ*|radiusTwo 2 P.par.Λ P.R| with hr
  have hr₀ : 0 ≤ r := by positivity
  refine ⟨2*(15*(16*M + 4*Co P.Kb P.par.Λ + Cc)) + 2*(256*(P.capCost + 136*(128*P.Kb)*r +
    16*(Co P.Kb P.par.Λ+8*M)) + 256*P.Kb*r),by positivity,fun {S h η} D θ => ⟨?_,?_⟩⟩
  · exact iSup₂_le fun q hq => ENNReal.ofReal_le_ofReal
      (D.buffer.toBufferSlab.lengthJ_le D.buffer.charts hq.1)
  have h₂ := D.slopeJ_norm h₁ hCc.le (fun f => (hO D f).1) (hA D) θ
  have h₃ := D.turnJ_norm h₁ (fun f => (hO D f).1) θ
  have e : 8*√P.par.Λ*radiusTwo 2 P.par.Λ P.R = r := by rw [hr,abs_of_pos D.outer_pos]
  rw [e] at h₃
  refine (add_le_add h₂ h₃).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) D.size.1.le)
    (mul_nonneg (by positivity) D.size.1.le),← add_mul]

end Curvature.Optical.Buffer
