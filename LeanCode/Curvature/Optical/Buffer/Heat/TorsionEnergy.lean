import Curvature.Optical.Buffer.Heat.TorsionSlope

/-!
# Face norms of the derivatives of the cut torsion

For `st:a19-angular-heat:one-forms`. The products in the pointwise bound of `d_P(ιζ(E_i))` are
replaced by squares, whose norms in `L²(P_t)` are squares of norms in `L⁴(P_t)`. The ordinary lemma
and the connection trace bound all terms, and the turned torsion is an entry of the broad first
angular lemma.
-/

open MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold NNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open PhaseSlab (face planeBasis)

/-- The fields whose norms in `L²(dt dA_t)` occur in the bound of `d_P(ιζ(E_i))`. -/
def torsionLinear : Fin 2 → OrdinaryLength := ![.nablaZeta,.zeta]

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

/-- The bound `2(|∇̸ζ| + |ζ|(|𝒜|+|∇N|+M))` of the differentials of the cut torsion. -/
def torsionBound (F : SliceFrame B.slab) (θ : Sphere) (M : ℝ) (q : ℝ × Space) : ℝ :=
  2 * (ordinaryLength B.phase θ .nablaZeta q + ordinaryLength B.phase θ .zeta q *
    (SliceFrame.size F.spatial q + ordinaryLength B.phase θ .gradN q + M))

/-- The terms which bound the differentials of the cut torsion. -/
def torsionTerm (F : SliceFrame B.slab) (θ : Sphere) (q : ℝ × Space) :
    (Fin 2 ⊕ Fin 4) ⊕ Unit → ℝ
  | .inl (.inl i) => ordinaryLength B.phase θ (torsionLinear i) q
  | .inl (.inr i) => ordinaryLength B.phase θ (shearSquare i) q ^ 2
  | .inr _ => SliceFrame.size F.spatial q ^ 2

theorem torsionTerm_nonneg (F : SliceFrame B.slab) (θ : Sphere) (q : ℝ × Space) :
    ∀ i, 0 ≤ B.torsionTerm F θ q i
  | .inl (.inl i) => ordinaryLength_nonneg B.phase θ (torsionLinear i) q
  | .inl (.inr _) => sq_nonneg _
  | .inr _ => sq_nonneg _

theorem torsionBound_nonneg (F : SliceFrame B.slab) (θ : Sphere) {M : ℝ} (hM : 0 ≤ M)
    (q : ℝ × Space) : 0 ≤ B.torsionBound F θ M q := by
  have hn (m : OrdinaryLength) := ordinaryLength_nonneg B.phase θ m q
  have hA : 0 ≤ SliceFrame.size F.spatial q := Real.sqrt_nonneg _
  exact mul_nonneg zero_le_two (add_nonneg (hn _)
    (mul_nonneg (hn _) (add_nonneg (add_nonneg hA (hn _)) hM)))

/-- The bound is at most `2(3+M)` times the sum of the terms. -/
theorem torsion_sum_le (F : SliceFrame B.slab) (θ : Sphere) {M : ℝ} (hM : 0 ≤ M)
    {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    B.torsionBound F θ M p ≤ 2*(3+M) * ∑ i, B.torsionTerm F θ p i := by
  have h₂ : ordinaryLength B.phase θ .gradN p ≤ ordinaryLength B.phase θ .chi p +
      ordinaryLength B.phase θ .kP p + (ordinaryLength B.phase θ .kappa p +
        ordinaryLength B.phase θ .zeta p) := gradN_le B.phase θ hp
  have e : ∑ i, B.torsionTerm F θ p i = ordinaryLength B.phase θ .nablaZeta p +
      ordinaryLength B.phase θ .zeta p + (ordinaryLength B.phase θ .chi p ^ 2 +
      ordinaryLength B.phase θ .kP p ^ 2 + ordinaryLength B.phase θ .zeta p ^ 2 +
      ordinaryLength B.phase θ .kappa p ^ 2) + SliceFrame.size F.spatial p ^ 2 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_four,
      Fintype.sum_unique]
    rfl
  have hn (m : OrdinaryLength) := ordinaryLength_nonneg B.phase θ m p
  have hA : 0 ≤ SliceFrame.size F.spatial p := Real.sqrt_nonneg _
  rw [e,torsionBound]
  have n₁ := hn .nablaZeta
  have n₂ := hn .zeta
  generalize ordinaryLength B.phase θ .nablaZeta p = n at *
  generalize ordinaryLength B.phase θ .chi p = x at *
  generalize ordinaryLength B.phase θ .kP p = k at *
  generalize ordinaryLength B.phase θ .zeta p = z at *
  generalize ordinaryLength B.phase θ .kappa p = y at *
  generalize ordinaryLength B.phase θ .gradN p = g at *
  generalize SliceFrame.size F.spatial p = a at *
  have h₃ : z * (a + g + M) ≤ z * (a + (x + k + (y + z)) + M) :=
    mul_le_mul_of_nonneg_left (by linarith) n₂
  have h₄ : z * (a + (x + k + (y + z))) ≤ 3 * (x^2 + k^2 + z^2 + y^2 + a^2) := by
    nlinarith [sq_nonneg (z - a),sq_nonneg (z - k),sq_nonneg (z - y),sq_nonneg (z - x),
      sq_nonneg k,sq_nonneg y,sq_nonneg x,sq_nonneg a]
  have h₅ : 0 ≤ x^2 + k^2 + z^2 + y^2 + a^2 := by positivity
  have h₆ := mul_nonneg hM h₅
  have h₇ := mul_nonneg hM n₁
  nlinarith

end BufferSlab

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ)

theorem tame_torsion (i : Fin 2) : Tame K Λ (torsionLinear i) := by
  fin_cases i
  · exact tame_of fun F => F.represents F.I.length_nablaZeta
  · exact tame_first 1

theorem torsion_linear_le (i : Fin 2) :
    F.face.norm₂ F.B (F.face.ordinary F.B (torsionLinear i)) ≤ F.face.ordinarySum F.B := by
  have h := (parts_le (Face.bulk_le_sum (f := F.face) (B := F.B)).2.1).2
  have h' := (parts_le (parts_le (parts_le h).1).1).1
  fin_cases i
  · exact (parts_le h').2
  · exact (parts_le h').1

/-- The bound of the differentials of the cut torsion in `L²` on one face. -/
theorem torsion_gradient (E : SliceFrame F.B.slab) {C : ℝ≥0∞}
    (hC : ∀ t ∈ Icc 0 F.S, F.face.sectionPower F.B 4
      (fun q => ENNReal.ofReal (SliceFrame.size E.spatial q)) t ≤ C) {M : ℝ} (hM : 0 ≤ M) :
    F.face.norm₂ F.B (fun q => ENNReal.ofReal (F.B.torsionBound E F.face.θ M q)) ≤
      ENNReal.ofReal (2*(3+M)) *
        (7 * (F.face.ordinarySum F.B + F.face.ordinarySum F.B ^ 2 + C ^ 2)) := by
  let W (i : (Fin 2 ⊕ Fin 4) ⊕ Unit) (q : ℝ × Space) : ℝ≥0∞ :=
    ENNReal.ofReal (F.B.torsionTerm E F.face.θ q i)
  set K := F.face.ordinarySum F.B + F.face.ordinarySum F.B ^ 2 + C ^ 2 with hK
  have k₁ : F.face.ordinarySum F.B ≤ K := le_self_add.trans le_self_add
  have k₂ : F.face.ordinarySum F.B ^ 2 ≤ K := le_add_self.trans le_self_add
  have k₃ : C ^ 2 ≤ K := le_add_self
  have hn (i : Fin 4) (q : ℝ × Space) :=
    ordinaryLength_nonneg F.B.phase F.face.θ (shearSquare i) q
  have hA := connection_measurable E F.face
  have hW : ∀ i, Measurable ((F.face.sheet F.B).restrict (W i))
    | .inl (.inl i) => tame_torsion i F
    | .inl (.inr i) => F.face.restrict_square (hn i) (tame_square i F)
    | .inr _ => F.face.restrict_square (fun q => Real.sqrt_nonneg _) hA
  have hN : ∀ i, F.face.norm₂ F.B (W i) ≤ K
    | .inl (.inl i) => (F.torsion_linear_le i).trans k₁
    | .inl (.inr i) => (F.face.norm₂_square_le (hn i) (tame_square i F)
        fun _ ht => F.square_le i ht).trans k₂
    | .inr _ => (F.face.norm₂_square_le (fun q => Real.sqrt_nonneg _) hA hC).trans k₃
  refine (F.face.norm₂_sum Finset.univ (2*(3+M)).toNNReal (fun i _ => hW i)
    fun q hq => ?_).trans ?_
  · refine (ENNReal.ofReal_le_ofReal (F.B.torsion_sum_le E F.face.θ hM hq.1)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ => F.B.torsionTerm_nonneg E F.face.θ q i]
    rfl
  · refine mul_le_mul_right ((Finset.sum_le_card_nsmul _ _ K fun i _ => hN i).trans_eq ?_) _
    rw [show (Finset.univ : Finset ((Fin 2 ⊕ Fin 4) ⊕ Unit)).card = 7 from rfl,nsmul_eq_mul,
      Nat.cast_ofNat]

end SignedFace

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- The functions `f_i = ιζ_ω(E_i)` of `st:a19-angular-heat:one-forms` in the common spatial frame,
where ζ is extended by zero on T and on the normal. -/
def PreparedBuffer.cutTorsion {P : Preparation p₀} {S h η I₀ : ℝ} (D : PreparedBuffer P S h η I₀)
    (i : Fin 3) (θ : Sphere) (q : ℝ × Space) : ℝ :=
  P.ι q.2 * (D.phase.jet q θ).zeta ((0:ℝ),D.frame.E i q)

/-- `‖d_P f_i‖ + ‖d_ω f_i‖ ≤ Cη` in `L²(dt dA_t)` on every face. -/
theorem AngularPrefix.cut_torsion_derivatives (P : AngularChoices p₀) : ∃ C : ℝ, 0 < C ∧
    ∀ {S h η : ℝ} (D : AngularPrefix P S h η) (v : ℝ) (θ : Sphere) (i : Fin 3),
      eLpNorm (fun q => D.buffer.phase.size q θ
          (one (D.buffer.phase.gradP θ (D.buffer.cutTorsion i θ) q))) 2
            (face D.buffer.phase v θ) +
        eLpNorm (fun q => angularD (fun ν => D.buffer.cutTorsion i ν q) θ) 2
          (face D.buffer.phase v θ) ≤ ENNReal.ofReal (C*η) := by
  obtain ⟨C,hC₀,hC⟩ := AngularPrefix.ordinary_derivatives
  obtain ⟨C',hC'₀,hC'⟩ := exists_connection_trace
  obtain ⟨M,hM₀,hM⟩ := cutoff_slice_gradient P.toPreparation
  set a := C P.Kb P.par.Λ with ha
  have ha₀ : 0 ≤ a := hC₀ _ _
  have hT : 1 ≤ transferConst P.Kb P.par.Λ := one_le_transferConst _ _
  refine ⟨2*(3+M)*(7*(a + a^2 + C'^2)) + 8*transferConst P.Kb P.par.Λ,by positivity,
    fun {S h η} D v θ i => ?_⟩
  set B := D.buffer.toBufferSlab with hB
  have hη := D.size
  let f : Face := ⟨v,θ,planeBasis θ⟩
  have hs : ∀ᵐ q ∂face B.phase v θ, q ∈ f.sheet B := f.measure_ae
  have h₁ : eLpNorm (fun q => D.buffer.phase.size q θ
      (one (D.buffer.phase.gradP θ (D.buffer.cutTorsion i θ) q))) 2 (face D.buffer.phase v θ) ≤
        ENNReal.ofReal (2*(3+M)*(7*(a + a^2 + C'^2))*η) := by
    have g₁ : eLpNorm (fun q => D.buffer.phase.size q θ
        (one (D.buffer.phase.gradP θ (D.buffer.cutTorsion i θ) q))) 2 (face D.buffer.phase v θ) ≤
          f.norm₂ B (fun q => ENNReal.ofReal (B.torsionBound D.buffer.frame θ M q)) := by
      refine eLpNorm_mono_enorm_ae (hs.mono fun q hq => ?_)
      rw [enorm_eq_self,Real.enorm_eq_ofReal (D.buffer.phase.size_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (torsion_slope_le (P := B.phase) hq.1 D.buffer.frame i
        (g := fun q => P.ι q.2) (P.ι_spec.1.comp contDiff_snd).contDiffOn ?_ (hM D.buffer q hq.1))
      have h := P.ι_spec.2.1 q.2
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
    refine g₁.trans (((D.signed f).torsion_gradient D.buffer.frame (C := ENNReal.ofReal (C'*η))
      (fun t ht => ?_) hM₀).trans ?_)
    · refine (eLpNorm_congr_enorm_ae (.of_forall fun x => ?_)).trans_le
        (parts_le (hC' D.buffer.input f t ht)).2
      exact (enorm_eq_self _).trans (Real.enorm_eq_ofReal (Real.sqrt_nonneg _)).symm
    have ho : (D.signed f).face.ordinarySum (D.signed f).B ≤ ENNReal.ofReal (a * η) := (hC D f).1
    calc _ ≤ ENNReal.ofReal (2*(3+M)) * (7 * (ENNReal.ofReal (a * η) +
          ENNReal.ofReal (a * η) ^ 2 + ENNReal.ofReal (C'*η) ^ 2)) := by gcongr
      _ = ENNReal.ofReal (2*(3+M) * (7 * (a * η + (a * η) ^ 2 + (C'*η) ^ 2))) := by
        have e₁ : 0 ≤ a * η := mul_nonneg ha₀ hη.1.le
        have e₂ : 0 ≤ C' * η := mul_nonneg hC'₀.le hη.1.le
        rw [← ENNReal.ofReal_pow e₁,← ENNReal.ofReal_pow e₂,
          ← ENNReal.ofReal_add e₁ (by positivity),← ENNReal.ofReal_add (by positivity)
          (by positivity),ENNReal.ofReal_mul (p := 2*(3+M)) (by positivity),
          ENNReal.ofReal_mul (p := (7:ℝ)) (by norm_num),ENNReal.ofReal_ofNat]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : η ^ 2 ≤ η := by nlinarith [hη.1,hη.2]
        have e₁ := mul_le_mul_of_nonneg_left e (sq_nonneg a)
        have e₂ := mul_le_mul_of_nonneg_left e (sq_nonneg C')
        have e₃ : 7 * (a * η + (a * η) ^ 2 + (C'*η) ^ 2) ≤ 7*(a + a^2 + C'^2)*η := by nlinarith
        have e₄ := mul_le_mul_of_nonneg_left e₃ (by positivity : 0 ≤ 2*(3+M))
        linarith
  have h₂ : eLpNorm (fun q => angularD (fun ν => D.buffer.cutTorsion i ν q) θ) 2
      (face D.buffer.phase v θ) ≤ ENNReal.ofReal (8*transferConst P.Kb P.par.Λ*η) := by
    refine le_trans ?_ (parts_le ((D.first_derivatives f).2.1 2)).1
    refine eLpNorm_mono_enorm_ae (hs.mono fun q hq => ?_)
    have h := P.ι_spec.2.1 q.2
    refine (ofReal_norm _).symm.trans_le ((ENNReal.ofReal_le_ofReal
      ((B.torsion_turn_le D.buffer.frame hq.1 f (P.ι q.2) i).trans
        (mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_))).trans_eq (enorm_eq_self _).symm)
    exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  refine (add_le_add h₁ h₂).trans_eq ?_
  have hT₀ : 0 ≤ transferConst P.Kb P.par.Λ := zero_le_one.trans hT
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hη.1.le)
    (mul_nonneg (by positivity) hη.1.le)]
  congr 1
  ring

end Curvature.Optical.Buffer
