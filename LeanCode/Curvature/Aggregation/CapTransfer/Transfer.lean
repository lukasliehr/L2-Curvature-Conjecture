import Curvature.Aggregation.CapTransfer.JointDensity

/-!
# Transfer of a separated normal monomial to two caps

Lemma `st:fd144-1:separate`. The Gram pairing of `λ^{-i} (λ')^{-i'} 𝒞(T,Y_ω,Y'_ω',O)` for a normal
monomial `T` is bounded by `C Λ^{-i-i'} θ₀^{-d₀} E L`, if the `L¹` norms of the products of the caps
of `Y`, of the conjugate caps of `Y'` and of `O` are at most `D_m D_n E L`. The physical measure is
any s-finite measure on the closed slab. The two instances are the volume of the slab and the
volume of a slice, where the arrays only have to be Borel on the slice. The constant only contains
the constants of the datum, the monomial and the contraction.
-/

open Filter Set MeasureTheory Metric
open scoped ComplexConjugate ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open Angular.Assembled (NormalMonomial coefficientSize degreeWeight)
open CapInputs
open Initial.Differentiate (unit unit_measurable)
open Optical
open Optical.NormalData (Event)
open TransportCap (SliceFrame rank)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {o : ℕ} {a b c : Type*} [Fintype a] [Fintype b]
    [Fintype c]

/-- The constant of the transfer. It is chosen from the constants of the datum, the monomial and
the contraction. -/
def transferConstant (κ : GeometryConstants) (T : NormalMonomial o) (C : Contraction o a b c) : ℝ :=
  C.size * κ.C ^ 2 * (T.bound κ.K * degreeWeight ^ 2)

omit [Fintype a] [Fintype b] [Fintype c] in
theorem transferConstant_nonneg (κ : GeometryConstants) (T : NormalMonomial o)
    (C : Contraction o a b c) : 0 ≤ transferConstant κ T C := by
  have h₁ := C.size_nonneg
  have h₂ : 0 ≤ T.bound κ.K := by
    have := κ.one_le_K
    unfold NormalMonomial.bound
    positivity
  unfold transferConstant
  positivity

variable {κ : GeometryConstants} (P : GeometryPair κ G) (e : SliceFrame G.slab)
    (T : NormalMonomial o) (C : Contraction o a b c) {i i' : ℤ}
    {Y : Event → Sphere → EuclideanSpace ℂ a} {Y' : Event → Sphere → EuclideanSpace ℂ b}
    {O : Event → EuclideanSpace ℂ c}

omit [Fintype a] [Fintype b] [Fintype c] in
/-- The product of two weights `D_m D_n`. -/
theorem weight_product (m n : ℕ) : P.D m * P.D n =
    κ.C ^ 2 * ((κ.A * P.spectral.c) ^ (m + n) * (1 + m) ^ 4 * (1 + n) ^ 4) := by
  simp only [ScalarPair.D,rank]
  ring

omit [Fintype b] [Fintype c] in
/-- The length of a cap is Borel up to a null set. -/
theorem cap_length_measurable {μ : Measure Event} (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 S) (m : Fin 2)
    (i : ℤ) (k : ℕ)
    (hY : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B m).restrict (Function.uncurry Y))) :
    AEMeasurable (fun q => ‖P.A m e i k Y q‖ₑ) μ := by
  letI := FiniteDimensional.proper_rclike ℂ (PiLp 2 fun _ : Fin k → Fin 3 => EuclideanSpace ℂ a)
  exact (slab_strongly hμ ((P.cap m).cap_borel e (-i) k hY).1).enorm

/-- **Lemma `st:fd144-1:separate`** for an s-finite physical measure on the closed slab. The density
of the pairing is absolutely integrable, and the pairing has the stated bound. -/
theorem separate_measure {μ : Measure Event} [SFinite μ] (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 S)
    (hi : i ∈ Icc (0:ℤ) 2) (hi' : i' ∈ Icc (0:ℤ) 2)
    (hY : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 0).restrict (Function.uncurry Y)))
    (hY' : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 1).restrict (Function.uncurry Y')))
    (hO : Measurable ((Icc 0 S ×ˢ univ).restrict O))
    (hraw : ∫⁻ p : Event × (Space × Space), ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ *
      (‖Y p.1 (unit p.2.1)‖ₑ * ‖Y' p.1 (unit p.2.2)‖ₑ * ‖O p.1‖ₑ) ∂μ.prod volume ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L)
    (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e i m Y q‖ₑ *
      ‖P.A 1 e i' n (fun q θ => conjArray (Y' q θ)) q‖ₑ * ‖O q‖ₑ ∂μ ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    Integrable (fun p : Event × (Space × Space) => pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 *
      separatedSymbol e T C i i' Y Y' O p.1 p.2) (μ.prod volume) ∧
    ‖P.pairing μ (separatedSymbol e T C i i' Y Y' O)‖ ≤
      transferConstant κ T C * (P.spectral.Λ ^ (-i - i') * P.gap ^ T.power * (P.E * L)) := by
  refine ⟨symbol_integrable P hY hY' hO hμ hi hi' hraw,?_⟩
  obtain ⟨d,-,hd,hs,hs'⟩ := (separated e P).expansion T
  have hY₂ : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 1).restrict
      (Function.uncurry fun q θ => conjArray (Y' q θ))) := conjArray_measurable.comp hY'
  have hr := scaleFactor_nonneg P (T := T) (i := i) (i' := i')
  have hE : 0 ≤ P.E := mul_nonneg (sq_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hB : 0 ≤ T.bound κ.K * degreeWeight ^ 2 := by
    have := κ.one_le_K
    unfold NormalMonomial.bound
    positivity
  have hm := raw_measurable P hY hY' hO hμ
  have hf : ∀ᵐ q ∂μ, ∫⁻ z : Space × Space, ‖pairWeight (P.η 0) (P.η 1) P.spectral.v z‖ₑ *
      (‖Y q (unit z.1)‖ₑ * ‖Y' q (unit z.2)‖ₑ * ‖O q‖ₑ) < ⊤ := by
    rw [lintegral_prod _ hm] at hraw
    exact ae_lt_top' hm.lintegral_prod_right' hraw
  have hterm (p : ℕ × ℕ) : AEMeasurable (fun q => ‖P.A 0 e i p.1 Y q‖ₑ *
      ‖P.A 1 e i' p.2 (fun q θ => conjArray (Y' q θ)) q‖ₑ * ‖O q‖ₑ) μ :=
    ((cap_length_measurable P e hμ 0 i p.1 hY).mul
      (cap_length_measurable P e hμ 1 i' p.2 hY₂)).mul (slab_strongly hμ hO).enorm
  have h₁ : ‖P.pairing μ (separatedSymbol e T C i i' Y Y' O)‖ₑ ≤
      ENNReal.ofReal (scaleFactor P T i i' * C.size) * (ENNReal.ofReal (κ.C ^ 2 * (P.E * L)) *
        ENNReal.ofReal (T.bound κ.K * degreeWeight ^ 2)) := by
    calc _ ≤ ∫⁻ q, ‖pairSection G.phase (P.η 0) (P.η 1) P.spectral.v
          (separatedSymbol e T C i i' Y Y' O) q‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ q, ∑' p : ℕ × ℕ, ENNReal.ofReal (scaleFactor P T i i' * C.size) *
          coefficientSize (d p.1 p.2) * (‖P.A 0 e i p.1 Y q‖ₑ *
            ‖P.A 1 e i' p.2 (fun q θ => conjArray (Y' q θ)) q‖ₑ * ‖O q‖ₑ) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hμ,hf] with q hq hq'
          exact section_bound P hd hs hY hY' hi hi' ⟨q,hq⟩ hq'.ne
      _ = ∑' p : ℕ × ℕ, ENNReal.ofReal (scaleFactor P T i i' * C.size) *
          coefficientSize (d p.1 p.2) * ∫⁻ q, (‖P.A 0 e i p.1 Y q‖ₑ *
            ‖P.A 1 e i' p.2 (fun q θ => conjArray (Y' q θ)) q‖ₑ * ‖O q‖ₑ) ∂μ := by
          rw [lintegral_tsum fun p => (hterm p).const_mul _]
          exact tsum_congr fun p => lintegral_const_mul'' _ (hterm p)
      _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (scaleFactor P T i i' * C.size) *
          (ENNReal.ofReal (κ.C ^ 2 * (P.E * L)) * (coefficientSize (d p.1 p.2) *
            ENNReal.ofReal ((κ.A * P.spectral.c) ^ (p.1 + p.2) * (1 + p.1) ^ 4 *
              (1 + p.2) ^ 4))) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          refine (mul_le_mul' le_rfl (hcap p.1 p.2)).trans_eq ?_
          rw [weight_product,show κ.C ^ 2 * ((κ.A * P.spectral.c) ^ (p.1 + p.2) *
            (1 + (p.1 : ℝ)) ^ 4 * (1 + (p.2 : ℝ)) ^ 4) * P.E * L = κ.C ^ 2 * (P.E * L) *
              ((κ.A * P.spectral.c) ^ (p.1 + p.2) * (1 + (p.1 : ℝ)) ^ 4 * (1 + (p.2 : ℝ)) ^ 4) by
                ring,ENNReal.ofReal_mul (p := κ.C ^ 2 * (P.E * L)) (by positivity)]
          ring
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hs')
  have hΛ := ScalarPair.Λ_pos P.spectral
  have h₂ : scaleFactor P T i i' * C.size * (κ.C ^ 2 * (P.E * L) *
      (T.bound κ.K * degreeWeight ^ 2)) = transferConstant κ T C *
        (P.spectral.Λ ^ (-i - i') * P.gap ^ T.power * (P.E * L)) := by
    rw [scaleFactor,transferConstant,sub_eq_add_neg (-i) i',zpow_add₀ hΛ.ne']
    ring
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg hr C.size_nonneg),h₂] at h₁
  rw [← ofReal_norm] at h₁
  refine (ENNReal.ofReal_le_ofReal_iff ?_).mp h₁
  exact mul_nonneg (transferConstant_nonneg κ T C) (mul_nonneg (mul_nonneg (zpow_nonneg hΛ.le _)
    (zpow_nonneg P.gap_pos.le _)) (mul_nonneg hE hL))

/-- The exponent of the centre distance is `-d₀` with `d₀ = 2a₀ + 2b₀ - m₀`. -/
theorem power_neg {o : ℕ} (T : NormalMonomial o) :
    T.power = -(2 * T.a + 2 * T.b - T.small : ℤ) := by
  unfold NormalMonomial.power
  ring

/-- **Lemma `st:fd144-1:separate`** on the slab with the volume `dV`. -/
theorem separate_slab (hi : i ∈ Icc (0:ℤ) 2) (hi' : i' ∈ Icc (0:ℤ) 2)
    (hY : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 0).restrict (Function.uncurry Y)))
    (hY' : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 1).restrict (Function.uncurry Y')))
    (hO : Measurable ((Icc 0 S ×ˢ univ).restrict O))
    (hraw : ∫⁻ p : Event × (Space × Space), ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ *
      (‖Y p.1 (unit p.2.1)‖ₑ * ‖Y' p.1 (unit p.2.2)‖ₑ * ‖O p.1‖ₑ) ∂G.dV.prod volume ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L)
    (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e i m Y q‖ₑ *
      ‖P.A 1 e i' n (fun q θ => conjArray (Y' q θ)) q‖ₑ * ‖O q‖ₑ ∂G.dV ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    Integrable (fun p : Event × (Space × Space) => pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 *
      separatedSymbol e T C i i' Y Y' O p.1 p.2) (G.dV.prod volume) ∧
    ‖P.pairing G.dV (separatedSymbol e T C i i' Y Y' O)‖ ≤ transferConstant κ T C *
      (P.spectral.Λ ^ (-i - i') * P.gap ^ (-(2 * T.a + 2 * T.b - T.small : ℤ)) * (P.E * L)) := by
  haveI := G.physical_measures.1
  rw [← power_neg]
  exact separate_measure P e T C G.physical_measures.2.1 hi hi' hY hY' hO hraw hL hcap

/-- The extension of a Borel array on one slice which does not depend on the time. -/
theorem section_extension {t : ℝ} {B : Set Sphere} {W : Type*} [MeasurableSpace W]
    {X : Event → Sphere → W}
    (hX : Measurable (((univ : Set Space) ×ˢ B).restrict fun p => X (t,p.1) p.2)) :
    Measurable (((Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ B).restrict
      (Function.uncurry fun (q : Event) θ => X (t,q.2) θ)) := by
  have h : Measurable fun p : ↥((Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ B) =>
      (⟨(p.1.1.2,p.1.2),⟨mem_univ _,p.2.2⟩⟩ : ↥((univ : Set Space) ×ˢ B)) :=
    Measurable.subtype_mk (((measurable_snd.comp measurable_fst).comp
      measurable_subtype_coe).prodMk (measurable_snd.comp measurable_subtype_coe))
  exact hX.comp h

/-- **Lemma `st:fd144-1:separate`** on the slice `Σ_t` with the volume `dμ_t`, for every
`t ∈ [0,S]`. Only the sections of the arrays at the time `t` occur, and only these have to be Borel.
Hence the arrays may be given on the slice alone. -/
theorem separate_slice {t : ℝ} (ht : t ∈ Icc 0 S) (hi : i ∈ Icc (0:ℤ) 2) (hi' : i' ∈ Icc (0:ℤ) 2)
    (hY : Measurable (((univ : Set Space) ×ˢ P.B 0).restrict fun p => Y (t,p.1) p.2))
    (hY' : Measurable (((univ : Set Space) ×ˢ P.B 1).restrict fun p => Y' (t,p.1) p.2))
    (hO : Measurable fun x : Space => O (t,x))
    (hraw : ∫⁻ p : Space × (Space × Space), ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ *
      (‖Y (t,p.1) (unit p.2.1)‖ₑ * ‖Y' (t,p.1) (unit p.2.2)‖ₑ * ‖O (t,p.1)‖ₑ)
        ∂(PhaseSlab.sliceVolume G.slab t).prod volume ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L)
    (hcap : ∀ m n : ℕ, ∫⁻ x, ‖P.A 0 e i m Y (t,x)‖ₑ *
      ‖P.A 1 e i' n (fun q θ => conjArray (Y' q θ)) (t,x)‖ₑ * ‖O (t,x)‖ₑ
        ∂PhaseSlab.sliceVolume G.slab t ≤ ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    Integrable (fun p : Space × (Space × Space) => pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 *
      separatedSymbol e T C i i' Y Y' O (t,p.1) p.2)
        ((PhaseSlab.sliceVolume G.slab t).prod volume) ∧
    ‖P.pairing ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t))
        (separatedSymbol e T C i i' Y Y' O)‖ ≤ transferConstant κ T C *
      (P.spectral.Λ ^ (-i - i') * P.gap ^ (-(2 * T.a + 2 * T.b - T.small : ℤ)) * (P.E * L)) := by
  obtain ⟨hf,hμ⟩ := G.physical_measures.2.2 t ht
  haveI := (PhaseSlab.sliceVolume_properties G.slab t).2.2
  have hj : MeasurableEmbedding (Prod.mk t : Space → Event) :=
    MeasurableEmbedding.prodMk_left t MeasurableEmbedding.id
  have hj' : MeasurableEmbedding (Prod.map (Prod.mk t) id :
      Space × (Space × Space) → Event × (Space × Space)) := hj.prodMap .id
  have hp : ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t)).prod
      (volume : Measure (Space × Space)) =
        ((PhaseSlab.sliceVolume G.slab t).prod volume).map (Prod.map (Prod.mk t) id) := by
    rw [← Measure.map_prod_map _ _ hj.measurable measurable_id,Measure.map_id]
  have h := separate_measure P e T C (Y := fun q θ => Y (t,q.2) θ) (Y' := fun q θ => Y' (t,q.2) θ)
    (O := fun q => O (t,q.2)) hμ hi hi' (section_extension hY)
    (section_extension hY') ((hO.comp measurable_snd).comp measurable_subtype_coe)
    (by rw [hp,hj'.lintegral_map]; exact hraw) hL
    (fun m n => by rw [hj.lintegral_map]; exact hcap m n)
  rw [hp,hj'.integrable_map_iff,power_neg] at h
  have h₁ := pairing_slice (P := G.phase) (η := P.η 0) (η' := P.η 1) (v := P.spectral.v)
    (B := separatedSymbol e T C i i' Y Y' O) t
  have h₂ := pairing_slice (P := G.phase) (η := P.η 0) (η' := P.η 1) (v := P.spectral.v)
    (B := separatedSymbol e T C i i' (fun q θ => Y (t,q.2) θ) (fun q θ => Y' (t,q.2) θ)
      fun q => O (t,q.2)) t
  exact ⟨h.1,(congrArg norm (h₁.trans h₂.symm)).trans_le h.2⟩

end Curvature.Aggregation.CapTransfer
