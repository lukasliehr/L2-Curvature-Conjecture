import Curvature.Aggregation.AngularProducts.Pair
import Curvature.Aggregation.AngularSlots.ScalarSlots
import Curvature.Aggregation.CapTransfer.TestTransport

/-!
# The opposite cap products of a separated pair

Lemma `st:fd139-1:test-transport` for the pairs of the field `(4)` of a signed prefix, in the form
of the transfer Lemma `st:fd144-1:separate`. The two transport records of an ordered pair satisfy
the hypotheses of the lemma, and their caps are the caps `A_σ^k[·;v₁]` of the pair records. The
symbol on the second cap may be any array whose length is at most the length in the table.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapTransfer
open FIO.Face (prefixSource)
open Optical.NormalData (Event)
open TransportCap (Cap SliceFrame rank)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    {κ : ProductConstants} {Xo Yo : Event → Sphere → Tensor Space 0 2} {lo hi : ℝ}

namespace ProductField

variable (h : ProductField κ X Xo Yo lo hi)

/-- The caps of the transport records of an ordered pair. -/
def testCaps (o : PairChoice X) (i : Fin 2) : Cap (X.transportAt h.compared) :=
  (o.cap i).transportCap h.compared (h.caps (o.cap i)).chord_transport

/-- They satisfy the hypotheses of `st:fd139-1:test-transport`. -/
theorem test_caps (o : PairChoice X) : X.TestCaps h.compared κ.one_le_Ksh h.cutoff Xo Yo κ.A₀ κ.C₀
    κ.K₁ (h.testCaps o) where
  record i := (h.caps (o.cap i)).transport
  level := rfl
  aperture := rfl
  own i θ hθ := by
    have hf (Z : CapInputs.CapField) {F : Event → ℝ}
        (hF : ∀ q : Event, q.1 ∈ Icc 0 S → F q = X.charted.size Z q θ) (v : ℝ) (d : ℝ≥0∞)
        (hd : d ∈ ({2,4,6} : Set ℝ≥0∞)) :
        eLpNorm F d (X.faceMeasure v θ) ≤ ENNReal.ofReal (κ.K₁ * η) := by
      rw [eLpNorm_congr_ae ((FIO.Face.prefix_ae (X := X) v θ).mono fun q hq => hF q hq)]
      exact (X.charted.face_le_own (mem_univ θ) v d (X.charted.size Z)).trans (h.own Z d hd)
    exact ⟨hf .chi fun q hq => X.charted.ordinary_chi hq θ,
      hf .d fun q hq => X.charted.ordinary_d hq θ,hf .k fun q hq => X.charted.ordinary_k hq θ,
      hf .zeta fun q hq => X.charted.ordinary_zeta hq θ,
      hf .alpha fun q hq => (X.charted.size_alpha hq θ).symm⟩
  centres := h.centres o
  separated := C.caps.one_le_r.trans o.separated.2

/-- The caps of the transport records are the caps of the pair records. -/
theorem testCaps_signed (o : PairChoice X) (i : Fin 2) (e : SliceFrame X.datum.slab) (a : ℤ)
    (k : ℕ) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (Y : Event → Sphere → W) :
    ((h.testCaps o i).capData.operator e).signed (-a) k Y = (h.pair o).A i e a k Y := rfl

end ProductField

/-- **The products of a separated pair.** The constant is chosen after the choices of the prefix and
the constants of the field. In either order `i` the first cap carries `G_ϖ = Lf + ϖ d f` or `f`, and
the second one any array `T` with `|T|` at most the length of the row `s`. -/
theorem pair_products (C : PrefixChoices p) (κ : ProductConstants)
    (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ κ.Ksh) : ∃ Ct : ℝ, 1 ≤ Ct ∧
    ∀ {S η : ℝ} {X : SignedPrefix C S η} {Xo Yo : Event → Sphere → Tensor Space 0 2} {lo hi : ℝ}
      (h : ProductField κ X Xo Yo lo hi) (o : PairChoice X), ∀ ϖ ∈ ({0,1} : Set ℝ),
      let P := h.pair o
      (∀ i, ∀ ω ∈ P.B i, ∀ v, eLpNorm (fun q => prefixSource X o.r ϖ q ω) 3
          (X.faceMeasure v ω) + eLpNorm (X.opticalSlab.gradLength fun q =>
            prefixSource X o.r ϖ q ω) (3/2) (X.faceMeasure v ω) ≤
              ENNReal.ofReal (Ct * X.e o.r)) ∧
      ∀ (i : Fin 2) (e : SliceFrame X.datum.slab) (m m' : ℕ),
        eLpNorm (P.A i e 1 m (scalarSlots (prefixSource X o.r ϖ))) 2 X.dV ≤
          ENNReal.ofReal (Ct * (P.W i m * P.spectral.Λ ^ (5 / 12 : ℝ))) ∧
        ∀ (s : TestRow) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
          {T : Event → Sphere → W}, (∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B i.rev,
            ‖T q θ‖ ≤ s.length X o.r q θ) →
          ∫⁻ q, ‖P.A i e 1 m (scalarSlots (s.first X o.r ϖ)) q‖ₑ * ‖P.A i.rev e 1 m' T q‖ₑ
              ∂X.dV ≤
            ENNReal.ofReal (P.D m * P.D m' * P.E * (Ct * (s.factor η *
              (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ s.exponent))))) := by
  obtain ⟨Ct,hCt,H⟩ := test_products C κ.one_le_Kf κ.one_le_Ktr κ.one_le_Ksh hχ κ.one_le_A₀
    κ.one_le_C₀ κ.one_le_K₁
  refine ⟨Ct,hCt,fun {S η X Xo Yo lo hi} h o ϖ hϖ => ?_⟩
  have hC : 0 ≤ Ct := zero_le_one.trans hCt
  have hA : 0 ≤ κ.A := zero_le_one.trans κ.one_le_A
  obtain ⟨h2,h3⟩ := H κ.A κ.Ktr_le κ.A₀_le h.face h.compared (h.test_caps o) o.r ϖ hϖ
  intro P
  have hc : 0 ≤ P.spectral.c := P.spectral.c_pos.le
  have hD (k : ℕ) : rank κ.A 1 P.spectral.c k ≤ P.D k :=
    CapInputs.rank_mono hA le_rfl zero_le_one κ.one_le_C hc k
  have hD0 (k : ℕ) : 0 ≤ rank κ.A 1 P.spectral.c k := CapInputs.rank_nonneg hA zero_le_one hc k
  have he : 0 ≤ X.e o.r := (X.e_pos o.r).le
  have hΛ : 0 ≤ P.spectral.Λ := zero_le_one.trans (one_le_pow₀ one_le_two)
  refine ⟨h2,fun i e m m' => ?_⟩
  obtain ⟨h4,h5⟩ := h3 i e m m'
  refine ⟨?_,fun s W _ _ T hT => ?_⟩
  · refine (eLpNorm_congr_enorm_ae (.of_forall fun q =>
      signed_unique (ι := Fin 0 → Fin 3) (h.testCaps o i) e (-1) m _ q)).trans_le (h4.trans ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hΛ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD m) he) (P.γ_nonneg i)
  · refine (lintegral_mono_ae ((X.transportAt h.compared).ae_slab.mono fun q hq => ?_)).trans
      ((h5 s).2.trans (ENNReal.ofReal_le_ofReal ?_))
    · refine mul_le_mul' (signed_unique (ι := Fin 0 → Fin 3) (h.testCaps o i) e (-1) m _ q).le ?_
      exact signed_array (h.testCaps o i.rev) e (-1) m' hq fun θ hθ =>
        (hT q hq θ hθ).trans (le_abs_self _)
    · have hs : 0 ≤ s.factor η := by
        cases s
        · exact zero_le_one
        · exact X.size.1.le
        · exact X.size.1.le
        · exact zero_le_one
      have h6 : 0 ≤ √P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ s.exponent) := by
        have h7 : 0 ≤ P.gap := norm_nonneg _
        have h8 := Real.rpow_nonneg hΛ s.exponent
        positivity
      have h7 : 0 ≤ P.E := mul_nonneg (sq_nonneg _) (mul_nonneg (P.γ_nonneg 0) (P.γ_nonneg 1))
      have h8 : rank κ.A 1 P.spectral.c m * rank κ.A 1 P.spectral.c m' ≤ P.D m * P.D m' :=
        mul_le_mul (hD m) (hD m') (hD0 m') ((hD0 m).trans (hD m))
      calc _ = rank κ.A 1 P.spectral.c m * rank κ.A 1 P.spectral.c m' * (P.E *
            (Ct * (s.factor η * (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ s.exponent))))) := by
            change Ct * (rank κ.A 1 P.spectral.c m * rank κ.A 1 P.spectral.c m' * P.E *
              s.factor η * (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ s.exponent))) = _
            ring
        _ ≤ _ := by
            refine (mul_le_mul_of_nonneg_right h8 (mul_nonneg h7
              (mul_nonneg hC (mul_nonneg hs h6)))).trans_eq ?_
            ring

end Curvature.Aggregation
