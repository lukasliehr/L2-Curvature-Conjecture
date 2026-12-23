import Curvature.Optical.Buffer.Angular.First
import Curvature.Optical.Buffer.Angular.Ordinary
import Curvature.Optical.Buffer.Angular.ShearGradient
import Curvature.Optical.Buffer.RayMeasure
import Curvature.Optical.Buffer.SectionTrace

/-!
# Compact derivative inputs for the shear, `st:fd115-1:shear-derivatives`

The gradient of the array `χ(E_i,E_j)` is bounded pointwise by first derivatives of χ and products
of χ with the connection of the frame and with `∇N`. The products are replaced by squares, whose
norms in `L²(P_t)` are squares of norms in `L⁴(P_t)`. The ordinary lemma and the connection trace
bound all terms with constants which depend on `K_b` and Λ. The turned shear is one of the entries
of the broad first angular lemma.
-/

open MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold NNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open PhaseSlab (planeBasis)

/-- The first derivatives in the bound of `|∇χ_fr|`. -/
def shearLinear : Fin 4 → OrdinaryLength := ![.nablaChi,.Lchi,.BchiHat,.Btau]

/-- The fields whose squares occur in the bound of `|∇χ_fr|`. -/
def shearSquare : Fin 4 → OrdinaryLength := ![.chi,.kP,.zeta,.kappa]

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

/-- `|d_ωχ|` for the projected extension of χ, with both spatial slots of the values and over a
round orthonormal basis. -/
def turnShear (θ : Sphere) (p : ℝ × Space) : ℝ :=
  √(∑ a, PhaseSlab.size B.slab p
    (two (angularD (fun ν => (B.phase.jet p ν).chi) θ (planeBasis θ a))) ^ 2)

/-- The terms which bound `|∇χ_fr|`. -/
def shearTerm (F : SliceFrame B.slab) (θ : Sphere) (q : ℝ × Space) : (Fin 4 ⊕ Fin 4) ⊕ Unit → ℝ
  | .inl (.inl i) => ordinaryLength B.phase θ (shearLinear i) q
  | .inl (.inr i) => ordinaryLength B.phase θ (shearSquare i) q ^ 2
  | .inr _ => SliceFrame.size F.spatial q ^ 2

theorem shearTerm_nonneg (F : SliceFrame B.slab) (θ : Sphere) (q : ℝ × Space) :
    ∀ i, 0 ≤ B.shearTerm F θ q i
  | .inl (.inl i) => ordinaryLength_nonneg B.phase θ (shearLinear i) q
  | .inl (.inr _) => sq_nonneg _
  | .inr _ => sq_nonneg _

/-- `|∇χ_fr|` is at most 36 times the sum of the terms. -/
theorem slopeChi_sum_le (F : SliceFrame B.slab) (θ : Sphere) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) : B.slopeChi F θ p ≤ 36 * ∑ i, B.shearTerm F θ p i := by
  have h := B.slopeChi_le F θ hp
  have h₁ : ordinaryLength B.phase θ .Bchi p ≤ ordinaryLength B.phase θ .BchiHat p +
      ordinaryLength B.phase θ .Btau p := DP_chi_le B.phase θ hp _
  have h₂ : ordinaryLength B.phase θ .gradN p ≤ ordinaryLength B.phase θ .chi p +
      ordinaryLength B.phase θ .kP p + (ordinaryLength B.phase θ .kappa p +
        ordinaryLength B.phase θ .zeta p) := gradN_le B.phase θ hp
  have e : ∑ i, B.shearTerm F θ p i = ordinaryLength B.phase θ .nablaChi p +
      ordinaryLength B.phase θ .Lchi p + ordinaryLength B.phase θ .BchiHat p +
      ordinaryLength B.phase θ .Btau p + (ordinaryLength B.phase θ .chi p ^ 2 +
      ordinaryLength B.phase θ .kP p ^ 2 + ordinaryLength B.phase θ .zeta p ^ 2 +
      ordinaryLength B.phase θ .kappa p ^ 2) + SliceFrame.size F.spatial p ^ 2 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_four,
      Fintype.sum_unique]
    rfl
  have hn (m : OrdinaryLength) := ordinaryLength_nonneg B.phase θ m p
  have hA : 0 ≤ SliceFrame.size F.spatial p := Real.sqrt_nonneg _
  rw [e]
  have n₁ := hn .nablaChi
  have n₂ := hn .Lchi
  have n₃ := hn .BchiHat
  have n₄ := hn .Btau
  have n₅ := hn .chi
  generalize ordinaryLength B.phase θ .nablaChi p = n at *
  generalize ordinaryLength B.phase θ .Lchi p = l at *
  generalize ordinaryLength B.phase θ .BchiHat p = m at *
  generalize ordinaryLength B.phase θ .Btau p = r at *
  generalize ordinaryLength B.phase θ .Bchi p = s at *
  generalize ordinaryLength B.phase θ .chi p = x at *
  generalize ordinaryLength B.phase θ .kP p = k at *
  generalize ordinaryLength B.phase θ .zeta p = z at *
  generalize ordinaryLength B.phase θ .kappa p = y at *
  generalize ordinaryLength B.phase θ .gradN p = g at *
  generalize SliceFrame.size F.spatial p = a at *
  have h₃ : x * (a + g) ≤ x * (a + (x + k + (y + z))) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) n₅
  have h₄ : 2 * (x * (a + (x + k + (y + z)))) ≤ 6 * (x^2 + k^2 + z^2 + y^2 + a^2) := by
    nlinarith [sq_nonneg (x - a),sq_nonneg (x - k),sq_nonneg (x - y),sq_nonneg (x - z),
      sq_nonneg k,sq_nonneg y,sq_nonneg z,sq_nonneg a]
  linarith

end BufferSlab

namespace Face

variable (f : Face) {S Λ : ℝ} {B : BufferSlab S Λ} {G : ℝ × Space → ℝ≥0∞}

/-- Bounds in `L²` on all sections of a face bound the norm for `dt dA_t`. -/
theorem norm₂_le_of_sections (hG : Measurable ((f.sheet B).restrict G)) {c : ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 S, f.sectionPower B 2 G t ≤ c) : f.norm₂ B G ≤ c := by
  have hm : Measurable ((f.sheet B).indicator G) := f.indicator_measurable hG
  have h₀ : f.norm₂ B G = eLpNorm ((f.sheet B).indicator G) 2 (f.measure B) :=
    eLpNorm_congr_ae (f.measure_ae.mono fun q hq => (indicator_of_mem hq G).symm)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [h₀,lintegral_sq,Face.measure,PhaseSlab.lintegral_face B.phase (hm.pow_const 2) f.v f.θ]
  calc _ ≤ ∫⁻ _ in Icc 0 S, c ^ 2 := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have h₂ : eLpNorm (fun x => (f.sheet B).indicator G (t,x)) 2 (f.area B t) =
            f.sectionPower B 2 G t :=
          eLpNorm_congr_ae ((f.area_ae ht).mono fun x hx => indicator_of_mem hx G)
        refine (lintegral_sq (μ := f.area B t)
          fun x => (f.sheet B).indicator G (t,x)).symm.trans_le ?_
        rw [h₂]
        exact pow_le_pow_left' (h t ht) 2
    _ = c ^ 2 * ENNReal.ofReal S := by rw [setLIntegral_const,Real.volume_Icc,sub_zero]
    _ ≤ c ^ 2 := mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr B.S_le)

theorem restrict_square {ℓ : ℝ × Space → ℝ} (h₀ : ∀ q, 0 ≤ ℓ q)
    (hG : Measurable ((f.sheet B).restrict fun q => ENNReal.ofReal (ℓ q))) :
    Measurable ((f.sheet B).restrict fun q => ENNReal.ofReal (ℓ q ^ 2)) := by
  have e : ((f.sheet B).restrict fun q => ENNReal.ofReal (ℓ q ^ 2)) =
      fun x => ((f.sheet B).restrict fun q => ENNReal.ofReal (ℓ q)) x ^ 2 :=
    funext fun x => ENNReal.ofReal_pow (h₀ x) 2
  rw [e]
  exact hG.pow_const 2

/-- The norm for `dt dA_t` of a square from the norms in `L⁴` on the sections. -/
theorem norm₂_square_le {ℓ : ℝ × Space → ℝ} (h₀ : ∀ q, 0 ≤ ℓ q)
    (hG : Measurable ((f.sheet B).restrict fun q => ENNReal.ofReal (ℓ q))) {c : ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 S, f.sectionPower B 4 (fun q => ENNReal.ofReal (ℓ q)) t ≤ c) :
    f.norm₂ B (fun q => ENNReal.ofReal (ℓ q ^ 2)) ≤ c ^ 2 := by
  have e : (fun q => ENNReal.ofReal (ℓ q ^ 2)) = fun q => ENNReal.ofReal (ℓ q) ^ 2 :=
    funext fun q => ENNReal.ofReal_pow (h₀ q) 2
  rw [e]
  refine f.norm₂_le_of_sections (hG.pow_const 2) fun t ht => ?_
  exact (f.sectionPower_sq B (fun q => ENNReal.ofReal (ℓ q)) t).trans_le
    (pow_le_pow_left' (h t ht) 2)

end Face

/-- The connection array of a frame is Borel on every face. -/
theorem connection_measurable {S Λ : ℝ} {B : BufferSlab S Λ} (F : SliceFrame B.slab) (f : Face) :
    Measurable ((f.sheet B).restrict fun q => ENNReal.ofReal (SliceFrame.size F.spatial q)) := by
  have h : ContinuousOn (fun q => ENNReal.ofReal (SliceFrame.size F.spatial q))
      (Icc 0 S ×ˢ (univ : Set Space)) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_finsetSum _ fun I _ => ContinuousOn.pow ?_ 2))
    exact (function_contDiff (F.conn_smooth I.1.succ I.2.1 I.2.2)).continuousOn
  exact (continuousOn_iff_continuous_restrict.mp
    (h.mono fun q hq => ⟨hq.1,mem_univ _⟩)).measurable

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ)

theorem tame_linear (i : Fin 4) : Tame K Λ (shearLinear i) := by
  fin_cases i
  · exact tame_of fun F => F.represents F.I.length_nablaChi
  · exact tame_of fun F => F.represents F.I.length_Lchi
  · exact tame_BchiHat
  · exact tame_Btau

theorem tame_square (i : Fin 4) : Tame K Λ (shearSquare i) := by
  fin_cases i
  · exact tame_first 0
  · exact tame_first 6
  · exact tame_first 1
  · exact tame_first 2

theorem linear_le (i : Fin 4) :
    F.face.norm₂ F.B (F.face.ordinary F.B (shearLinear i)) ≤ F.face.ordinarySum F.B := by
  have hb := Face.bulk_le_sum (f := F.face) (B := F.B)
  have hE := (parts_le hb.2.1).1
  fin_cases i
  · exact (parts_le (parts_le (parts_le (parts_le hE).1).1).1).2
  · exact (parts_le (parts_le (parts_le hE).1).1).2
  · exact (parts_le (parts_le hb.2.2).1).1
  · exact F.face.norm₂_le_of_sections (tame_Btau F) fun t ht => Face.derivative_le_sum 1 ht

theorem square_le (i : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 F.S) :
    F.face.sectionPower F.B 4 (F.face.ordinary F.B (shearSquare i)) t ≤
      F.face.ordinarySum F.B := by
  fin_cases i
  · exact (parts_le (Face.field_le_sum 0 ht)).2
  · exact (parts_le (Face.field_le_sum 1 ht)).2
  · exact (parts_le (Face.field_le_sum 2 ht)).2
  · exact (parts_le (Face.field_le_sum 3 ht)).2

/-- `‖∇χ_fr‖₂` on one face from the ordinary sum and the connection trace. -/
theorem shear_gradient (E : SliceFrame F.B.slab) {C : ℝ≥0∞}
    (hC : ∀ t ∈ Icc 0 F.S, F.face.sectionPower F.B 4
      (fun q => ENNReal.ofReal (SliceFrame.size E.spatial q)) t ≤ C) :
    F.face.norm₂ F.B (fun q => ENNReal.ofReal (F.B.slopeChi E F.face.θ q)) ≤
      36 * (9 * (F.face.ordinarySum F.B + F.face.ordinarySum F.B ^ 2 + C ^ 2)) := by
  let W (i : (Fin 4 ⊕ Fin 4) ⊕ Unit) (q : ℝ × Space) : ℝ≥0∞ :=
    ENNReal.ofReal (F.B.shearTerm E F.face.θ q i)
  set K := F.face.ordinarySum F.B + F.face.ordinarySum F.B ^ 2 + C ^ 2 with hK
  have k₁ : F.face.ordinarySum F.B ≤ K := le_self_add.trans le_self_add
  have k₂ : F.face.ordinarySum F.B ^ 2 ≤ K := le_add_self.trans le_self_add
  have k₃ : C ^ 2 ≤ K := le_add_self
  have hn (i : Fin 4) (q : ℝ × Space) :=
    ordinaryLength_nonneg F.B.phase F.face.θ (shearSquare i) q
  have hA := connection_measurable E F.face
  have hW : ∀ i, Measurable ((F.face.sheet F.B).restrict (W i))
    | .inl (.inl i) => tame_linear i F
    | .inl (.inr i) => F.face.restrict_square (hn i) (tame_square i F)
    | .inr _ => F.face.restrict_square (fun q => Real.sqrt_nonneg _) hA
  have hN : ∀ i, F.face.norm₂ F.B (W i) ≤ K
    | .inl (.inl i) => (F.linear_le i).trans k₁
    | .inl (.inr i) => (F.face.norm₂_square_le (hn i) (tame_square i F)
        fun _ ht => F.square_le i ht).trans k₂
    | .inr _ => (F.face.norm₂_square_le (fun q => Real.sqrt_nonneg _) hA hC).trans k₃
  refine (F.face.norm₂_sum Finset.univ 36 (fun i _ => hW i) fun q hq => ?_).trans ?_
  · refine (ENNReal.ofReal_le_ofReal (F.B.slopeChi_sum_le E F.face.θ hq.1)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun i _ => F.B.shearTerm_nonneg E F.face.θ q i,
      ENNReal.ofReal_ofNat,ENNReal.coe_ofNat]
  · rw [ENNReal.coe_ofNat]
    refine mul_le_mul_right ((Finset.sum_le_card_nsmul _ _ K fun i _ => hN i).trans_eq ?_) _
    rw [show (Finset.univ : Finset ((Fin 4 ⊕ Fin 4) ⊕ Unit)).card = 9 from rfl,nsmul_eq_mul,
      Nat.cast_ofNat]

end SignedFace

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
    (D : AngularPrefix P S h η)

/-- `X_ω(d_ωχ) ≤ 16M(K_b,Λ)η`. -/
theorem AngularPrefix.turnShear_le (θ : Sphere) :
    D.buffer.toBufferSlab.faceSectionNorm θ (fun q => ENNReal.ofReal
      (D.buffer.toBufferSlab.turnShear θ q)) (Icc 0 S ×ˢ univ) ≤
        ENNReal.ofReal (16*transferConst P.Kb P.par.Λ*η) := by
  set B := D.buffer.toBufferSlab with hB
  let G : ℝ × Space → ℝ≥0∞ := fun q => ENNReal.ofReal (B.turnShear θ q)
  have h (v : ℝ) := (D.first_derivatives ⟨v,θ,planeBasis θ⟩).2.1 1
  have hc : 0 ≤ transferConst P.Kb P.par.Λ := zero_le_one.trans (one_le_transferConst _ _)
  have hi := B.norms_mono (p := 2) (θ := θ) (ℓ₁ := (Icc 0 S ×ˢ (univ : Set Space)).indicator G)
    (ℓ₂ := G) fun q hq => (indicator_of_mem hq G).le
  have h₁ : B.ownNorm 2 θ G ≤ ENNReal.ofReal (8*transferConst P.Kb P.par.Λ*η) :=
    iSup_le fun v => (parts_le (h v)).1
  have h₂ : B.secNorm 2 θ G ≤ ENNReal.ofReal (8*transferConst P.Kb P.par.Λ*η) :=
    iSup₂_le fun t ht => iSup_le fun v => (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
      (⟨v,θ,planeBasis θ⟩ : Face).sectionNorm B
        ((⟨v,θ,planeBasis θ⟩ : Face).angularList B 1) t) t ht).trans (parts_le (h v)).2
  refine (add_le_add (hi.1.trans h₁) (hi.2.trans h₂)).trans_eq ?_
  have h₃ : 0 ≤ 8*transferConst P.Kb P.par.Λ*η := mul_nonneg (by positivity) D.size.1.le
  rw [← ENNReal.ofReal_add h₃ h₃]
  congr 1
  ring

/-- **Lemma** `st:fd115-1:shear-derivatives`. The constant depends on the broad constant `K_b` and
the metric constant Λ alone. The chart and frame constants of the prepared buffer are 2 and `2√2`.
The first term is the supremum over all levels of the norms in `L²(dt dA_t)` of the gradients of
the entries `χ(E_i,E_j)`. -/
theorem AngularPrefix.shear_derivatives : ∃ C : ℝ → ℝ → ℝ, (∀ K Λ, 0 < C K Λ) ∧
    ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
      {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
      (D : AngularPrefix P S h η) (θ : Sphere),
        D.buffer.toBufferSlab.ownNorm 2 θ (fun q => ENNReal.ofReal
          (D.buffer.toBufferSlab.slopeChi D.buffer.frame θ q)) +
        D.buffer.toBufferSlab.faceSectionNorm θ (fun q => ENNReal.ofReal
          (D.buffer.toBufferSlab.turnShear θ q)) (Icc 0 S ×ˢ univ) ≤
            ENNReal.ofReal (C P.Kb P.par.Λ * η) := by
  obtain ⟨C,hC₀,hC⟩ := AngularPrefix.ordinary_derivatives
  obtain ⟨C',hC'₀,hC'⟩ := exists_connection_trace
  refine ⟨fun K Λ => 324*(C K Λ + C K Λ ^ 2 + C' ^ 2) + 16*transferConst K Λ,fun K Λ => ?_,
    fun {c A p P S h η} D θ => ?_⟩
  · have h₁ := hC₀ K Λ
    have h₂ := one_le_transferConst K Λ
    positivity
  set B := D.buffer.toBufferSlab with hB
  have hη := D.size
  have hc := hC₀ P.Kb P.par.Λ
  have hM : 0 ≤ transferConst P.Kb P.par.Λ := zero_le_one.trans (one_le_transferConst _ _)
  have h₁ : B.ownNorm 2 θ (fun q => ENNReal.ofReal (B.slopeChi D.buffer.frame θ q)) ≤
      ENNReal.ofReal (324*(C P.Kb P.par.Λ + C P.Kb P.par.Λ ^ 2 + C' ^ 2)*η) := by
    refine iSup_le fun v => ?_
    let f : Face := ⟨v,θ,planeBasis θ⟩
    refine ((D.signed f).shear_gradient D.buffer.frame (C := ENNReal.ofReal (C'*η))
      fun t ht => ?_).trans ?_
    · refine (eLpNorm_congr_enorm_ae (.of_forall fun x => ?_)).trans_le
        (parts_le (hC' D.buffer.input f t ht)).2
      exact (enorm_eq_self _).trans (Real.enorm_eq_ofReal (Real.sqrt_nonneg _)).symm
    have ho : (D.signed f).face.ordinarySum (D.signed f).B ≤
        ENNReal.ofReal (C P.Kb P.par.Λ * η) := (hC D f).1
    calc _ ≤ 36 * (9 * (ENNReal.ofReal (C P.Kb P.par.Λ * η) +
          ENNReal.ofReal (C P.Kb P.par.Λ * η) ^ 2 + ENNReal.ofReal (C'*η) ^ 2)) := by gcongr
      _ = ENNReal.ofReal (36 * (9 * (C P.Kb P.par.Λ * η + (C P.Kb P.par.Λ * η) ^ 2 +
          (C'*η) ^ 2))) := by
        have e₁ : 0 ≤ C P.Kb P.par.Λ * η := mul_nonneg hc hη.1.le
        have e₂ : 0 ≤ C' * η := mul_nonneg hC'₀.le hη.1.le
        rw [← ENNReal.ofReal_pow e₁,← ENNReal.ofReal_pow e₂,← ENNReal.ofReal_add e₁ (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : η ^ 2 ≤ η := by nlinarith [hη.1,hη.2]
        have e₁ := mul_le_mul_of_nonneg_left e (sq_nonneg (C P.Kb P.par.Λ))
        have e₂ := mul_le_mul_of_nonneg_left e (sq_nonneg C')
        nlinarith
  refine (add_le_add h₁ (D.turnShear_le θ)).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hη.1.le)
    (mul_nonneg (by positivity) hη.1.le)]
  congr 1
  ring

end Curvature.Optical.Buffer
