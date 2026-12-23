import Curvature.Aggregation.CapInputs.Pairing
import Curvature.Aggregation.CapTransfer.ProductSeries
import Curvature.Aggregation.CapTransfer.RawCap
import Curvature.Aggregation.CapTransfer.SeparatedPair

/-!
# The Gram density of a separated monomial at a point

For Lemma `st:fd144-1:separate`. At every point of the closed slab the Gram density of
`λ^{-i} (λ')^{-i'} 𝒞(T,Y_ω,Y'_ω',O)` is the sum over the two ranks of bilinear expressions in the
frequency densities of the caps of `Y` and of the conjugate of `Y'`. The raw absolute integral makes
the series integrable term by term, so that the section of the pairing is bounded by the series of
the products of the lengths of the two caps and of `O`.
-/

open Filter Set MeasureTheory Metric
open scoped ComplexConjugate ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open Angular.Assembled (NormalMonomial coefficientSize contract increments)
open CapInputs
open Initial.Differentiate (unit unit_measurable)
open Optical.NormalData (Event)
open TransportCap (SliceFrame power)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} (e : SliceFrame G.slab) {o : ℕ} {a b c : Type*}

/-- The symbol `λ^{-i} (λ')^{-i'} 𝒞(T,Y_ω,Y'_ω',O)` at `ξ = λω`, `ξ' = λ'ω'`. -/
def separatedSymbol (T : NormalMonomial o) (C : Contraction o a b c) (i i' : ℤ)
    (Y : Event → Sphere → EuclideanSpace ℂ a) (Y' : Event → Sphere → EuclideanSpace ℂ b)
    (O : Event → EuclideanSpace ℂ c) (q : Event) (z : Space × Space) : ℂ :=
  ((‖z.1‖ ^ (-i) * ‖z.2‖ ^ (-i') : ℝ) : ℂ) *
    C.value (monomial e T q (unit z.1) (unit z.2)) (Y q (unit z.1)) (Y' q (unit z.2)) (O q)

variable {κ : GeometryConstants} (P : GeometryPair κ G) {e} {T : NormalMonomial o}
    {C : Contraction o a b c} {i i' : ℤ} {Y : Event → Sphere → EuclideanSpace ℂ a}
    {Y' : Event → Sphere → EuclideanSpace ℂ b} {O : Event → EuclideanSpace ℂ c}

/-- The scalar factor of the density of one cap. -/
def capFactor (m : Fin 2) (i : ℤ) (q : Event) (ξ : Space) : ℂ :=
  Complex.exp (Complex.I * ↑(‖ξ‖ * G.phase.phase (unit ξ) q)) *
    (P.cap m).datum.h (-i) ξ * (P.η m (unit ξ) : ℂ)

/-- The scale factor `Λ^{-i} Λ^{-i'} θ₀^{m₀-2a₀-2b₀}`. -/
def scaleFactor (T : NormalMonomial o) (i i' : ℤ) : ℝ :=
  P.spectral.Λ ^ (-i) * P.spectral.Λ ^ (-i') * P.gap ^ T.power

theorem scaleFactor_nonneg : 0 ≤ scaleFactor P T i i' := by
  have h₁ := (ScalarPair.Λ_pos P.spectral).le
  have h₂ := P.gap_pos.le
  unfold scaleFactor
  positivity

theorem density_entry [Fintype a] (m : Fin 2) (i : ℤ) (k : ℕ) {q : Event} {ξ : Space}
    (hξ : ξ ≠ 0) (I : Fin k → Fin 3) (j : a) :
    capDensity P.toScalarPair m e i k Y q ξ I j = capFactor P m i q ξ *
      (((∏ n, e.vector q ((P.cap m).w q (unit ξ)) (I n) : ℝ) : ℂ) * Y q (unit ξ) j) := by
  rw [capDensity,Spectral.integrand_apply _ _ _ hξ]
  change (Complex.exp _ * _) * ((((P.cap m).η (unit ξ) : ℝ) : ℂ) * (_ * _)) = _
  rw [capFactor]
  exact (mul_assoc _ _ _).symm

/-- The phase, the weights and the radial powers split into the factors of the two caps. -/
theorem factor_split (q : Event) (z : Space × Space) :
    Complex.exp (Complex.I * ↑(Optical.Canonical.Φ G.phase q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖)) *
        (pairWeight (P.η 0) (P.η 1) P.spectral.v z *
          ((‖z.1‖ ^ (-i) * ‖z.2‖ ^ (-i') : ℝ) : ℂ)) =
      ((P.spectral.Λ ^ (-i) * P.spectral.Λ ^ (-i') : ℝ) : ℂ) *
        (capFactor P 0 i q z.1 * conj (capFactor P 1 i' q z.2)) := by
  have hΛ : P.spectral.Λ ≠ 0 := (ScalarPair.Λ_pos P.spectral).ne'
  have h₁ (r : ℝ) (n : ℤ) : r ^ (-n) = P.spectral.Λ ^ (-n) * (r / P.spectral.Λ) ^ (-n) := by
    rw [div_zpow,mul_div_cancel₀ _ (zpow_ne_zero _ hΛ)]
  have h₂ : Complex.exp (Complex.I *
        ↑(Optical.Canonical.Φ G.phase q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖)) =
      Complex.exp (Complex.I * ↑(‖z.1‖ * G.phase.phase (unit z.1) q)) *
        conj (Complex.exp (Complex.I * ↑(‖z.2‖ * G.phase.phase (unit z.2) q))) := by
    rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
    congr 1
    simp only [Optical.Canonical.Φ]
    push_cast
    ring
  have h₃ (m : Fin 2) (n : ℤ) (ξ : Space) : (P.cap m).datum.h (-n) ξ =
      (((‖ξ‖ / P.spectral.Λ) ^ (-n) : ℝ) : ℂ) * P.spectral.v ξ := rfl
  rw [h₂,h₁ ‖z.1‖ i,h₁ ‖z.2‖ i']
  simp only [capFactor,h₃,pairWeight,map_mul,Complex.conj_ofReal]
  push_cast
  ring

section Expansion

variable {d : ∀ k l : ℕ, SlabPoint S → (Fin o → Fin 3) → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ}
    (hd : ∀ x : SlabPoint S, ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1, ∀ J, HasSum
      (fun p : ℕ × ℕ => P.gap ^ T.power * contract (d p.1 p.2 x J)
        (increments (fun x : SlabPoint S => e.basis x.1) (fun θ x => G.N x.1 θ) P.spectral.Λ
          (P.ν 0) (P.ν 1) θ θ' x))
      (monomial e T x.1 θ θ' J))

omit κ in
/-- The contraction after the expansion is the bilinear form of the two caps. -/
theorem form_terms {k l : ℕ} (D : (Fin o → Fin 3) → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ)
    {u w : Fin 3 → ℝ} {A B : ℂ} (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b)
    (z : EuclideanSpace ℂ c) {X₁ : PiLp 2 fun _ : Fin k → Fin 3 => EuclideanSpace ℂ a}
    {X₂ : PiLp 2 fun _ : Fin l → Fin 3 => EuclideanSpace ℂ b}
    (h₁ : ∀ I j, X₁ I j = A * (((∏ n, u (I n) : ℝ) : ℂ) * x j))
    (h₂ : ∀ I j, X₂ I j = B * (((∏ n, w (I n) : ℝ) : ℂ) * conj (y j))) :
    ∑ s, C.coeff s * (contract (D (C.slot s)) (u,w) : ℂ) *
        (x (C.first s) * y (C.second s) * z (C.third s)) * (A * conj B) =
      ∑ s, ∑ I, ∑ J, C.coeff s * z (C.third s) * (D (C.slot s) I J : ℂ) *
        (X₁ I (C.first s) * conj (X₂ J (C.second s))) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [contract]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [h₁,h₂]
  simp only [map_mul,Complex.conj_conj,Complex.conj_ofReal]
  push_cast
  ring

variable [Fintype a] [Fintype b]
include hd

/-- The Gram density is the sum over the ranks of bilinear forms in the densities of the caps. -/
theorem density_expansion (x : SlabPoint S) (z : Space × Space) :
    HasSum (fun p : ℕ × ℕ => ((scaleFactor P T i i' : ℝ) : ℂ) • capForm C (d p.1 p.2 x) (O x.1)
        (capDensity P.toScalarPair 0 e i p.1 Y x.1 z.1)
        (capDensity P.toScalarPair 1 e i' p.2 (fun q θ => conjArray (Y' q θ)) x.1 z.2))
      (pairDensity G.phase (P.η 0) (P.η 1) P.spectral.v
        (separatedSymbol e T C i i' Y Y' O) x.1 z) := by
  have hoff (h : (z.1 = 0 ∨ unit z.1 ∉ P.B 0) ∨ z.2 = 0 ∨ unit z.2 ∉ P.B 1) :
      pairWeight (P.η 0) (P.η 1) P.spectral.v z = 0 := by
    rw [pairWeight]
    push_cast
    rcases h with h | h
    · have := weight_zero P.toScalarPair 0 h
      linear_combination (P.η 1 (unit z.2) : ℂ) * conj (P.spectral.v z.2) * this
    · have := congrArg conj (weight_zero P.toScalarPair 1 h)
      rw [map_mul,Complex.conj_ofReal,map_zero] at this
      linear_combination (P.η 0 (unit z.1) : ℂ) * P.spectral.v z.1 * this
  by_cases h₁ : z.1 = 0 ∨ unit z.1 ∉ P.B 0
  · rw [pairDensity,hoff (.inl h₁),zero_mul,mul_zero]
    simp only [density_off h₁,map_zero,zero_apply,smul_zero]
    exact hasSum_zero
  by_cases h₂ : z.2 = 0 ∨ unit z.2 ∉ P.B 1
  · rw [pairDensity,hoff (.inr h₂),zero_mul,mul_zero]
    simp only [density_off h₂,map_zero,smul_zero]
    exact hasSum_zero
  push Not at h₁ h₂
  have hs := hasSum_sum (s := Finset.univ) fun (s : C.terms) _ =>
    ((Complex.hasSum_ofReal.mpr (hd x (unit z.1) h₁.2 (unit z.2) h₂.2 (C.slot s))).mul_left
      (C.coeff s)).mul_right (Y x.1 (unit z.1) (C.first s) * Y' x.1 (unit z.2) (C.second s) *
        O x.1 (C.third s))
  have hr := hs.mul_left (Complex.exp (Complex.I * ↑(Optical.Canonical.Φ G.phase x.1 (unit z.1)
    (unit z.2) ‖z.1‖ ‖z.2‖)) * (pairWeight (P.η 0) (P.η 1) P.spectral.v z *
      ((‖z.1‖ ^ (-i) * ‖z.2‖ ^ (-i') : ℝ) : ℂ)))
  have hv : pairDensity G.phase (P.η 0) (P.η 1) P.spectral.v (separatedSymbol e T C i i' Y Y' O)
      x.1 z = Complex.exp (Complex.I * ↑(Optical.Canonical.Φ G.phase x.1 (unit z.1) (unit z.2)
        ‖z.1‖ ‖z.2‖)) * (pairWeight (P.η 0) (P.η 1) P.spectral.v z *
          ((‖z.1‖ ^ (-i) * ‖z.2‖ ^ (-i') : ℝ) : ℂ)) *
        ∑ s, C.coeff s * (monomial e T x.1 (unit z.1) (unit z.2) (C.slot s) : ℂ) *
          (Y x.1 (unit z.1) (C.first s) * Y' x.1 (unit z.2) (C.second s) *
            O x.1 (C.third s)) := by
    rw [pairDensity,separatedSymbol,Contraction.value]
    ring
  rw [hv]
  refine (congrArg (HasSum · _) (funext fun p => ?_)).mpr hr
  rw [factor_split,smul_eq_mul,capForm_apply,← form_terms (C := C) (d p.1 p.2 x)
    (u := fun j => e.vector x.1 ((P.cap 0).w x.1 (unit z.1)) j)
    (w := fun j => e.vector x.1 ((P.cap 1).w x.1 (unit z.2)) j)
    (A := capFactor P 0 i x.1 z.1) (B := capFactor P 1 i' x.1 z.2) (Y x.1 (unit z.1))
    (Y' x.1 (unit z.2)) (O x.1) (density_entry P 0 i p.1 h₁.1)
    (density_entry P 1 i' p.2 h₂.1),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw : increments (fun x : SlabPoint S => e.basis x.1) (fun θ x => G.N x.1 θ) P.spectral.Λ
      (P.ν 0) (P.ν 1) (unit z.1) (unit z.2) x =
        (fun j => e.vector x.1 ((P.cap 0).w x.1 (unit z.1)) j,
          fun j => e.vector x.1 ((P.cap 1).w x.1 (unit z.2)) j) :=
    Prod.ext (funext fun j => (increments_eq e P x _ _ j).1)
      (funext fun j => (increments_eq e P x _ _ j).2)
  rw [hw,scaleFactor]
  push_cast
  ring

variable [Fintype c]
    (hs : ∑' p : ℕ × ℕ, coefficientSize (d p.1 p.2) *
      ENNReal.ofReal ((2 * max 1 (max κ.A κ.K) * P.spectral.c) ^ (p.1 + p.2)) ≤
        ENNReal.ofReal (T.bound κ.K))
    (hY : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 0).restrict (Function.uncurry Y)))
    (hY' : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 1).restrict (Function.uncurry Y')))
include hs hY hY'

/-- At a point where the raw length has a finite integral over both frequencies, the section of the
pairing is bounded by the series of the products of the lengths of the two caps and of `O`. -/
theorem section_bound (hi : i ∈ Icc (0:ℤ) 2) (hi' : i' ∈ Icc (0:ℤ) 2) (x : SlabPoint S)
    (hraw : ∫⁻ z : Space × Space, ‖pairWeight (P.η 0) (P.η 1) P.spectral.v z‖ₑ *
      (‖Y x.1 (unit z.1)‖ₑ * ‖Y' x.1 (unit z.2)‖ₑ * ‖O x.1‖ₑ) ≠ ⊤) :
    ‖pairSection G.phase (P.η 0) (P.η 1) P.spectral.v (separatedSymbol e T C i i' Y Y' O) x.1‖ₑ ≤
      ∑' p : ℕ × ℕ, ENNReal.ofReal (scaleFactor P T i i' * C.size) * coefficientSize (d p.1 p.2) *
        (‖P.A 0 e i p.1 Y x.1‖ₑ * ‖P.A 1 e i' p.2 (fun q θ => conjArray (Y' q θ)) x.1‖ₑ *
          ‖O x.1‖ₑ) := by
  have hr := scaleFactor_nonneg P (T := T) (i := i) (i' := i')
  by_cases hO : O x.1 = 0
  · have h₀ : pairSection G.phase (P.η 0) (P.η 1) P.spectral.v
        (separatedSymbol e T C i i' Y Y' O) x.1 = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
      rw [pairDensity,separatedSymbol,hO,C.value_zero]
      simp
    rw [h₀,enorm_zero]
    exact zero_le
  have hY₂ : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 1).restrict
      (Function.uncurry fun q θ => conjArray (Y' q θ))) := conjArray_measurable.comp hY'
  have hm₁ := raw_borel (P := P.toScalarPair) (m := 0) hY x.2
  have hm₂ := raw_borel (P := P.toScalarPair) (m := 1) hY₂ x.2
  have hH : (∫⁻ ξ, rawLength P.toScalarPair 0 Y x.1 ξ) *
      (∫⁻ ξ, rawLength P.toScalarPair 1 (fun q θ => conjArray (Y' q θ)) x.1 ξ) ≠ ⊤ := by
    have h₁ (z : Space × Space) : ‖pairWeight (P.η 0) (P.η 1) P.spectral.v z‖ₑ *
        (‖Y x.1 (unit z.1)‖ₑ * ‖Y' x.1 (unit z.2)‖ₑ * ‖O x.1‖ₑ) =
        rawLength P.toScalarPair 0 Y x.1 z.1 *
          rawLength P.toScalarPair 1 (fun q θ => conjArray (Y' q θ)) x.1 z.2 * ‖O x.1‖ₑ := by
      have h₂ (m : Fin 2) (θ : Sphere) : ‖((P.η m θ : ℝ) : ℂ)‖ₑ = ‖P.η m θ‖ₑ := by
        rw [← ofReal_norm,← ofReal_norm,Complex.norm_real]
      have h₃ : ‖conjArray (Y' x.1 (unit z.2))‖ₑ = ‖Y' x.1 (unit z.2)‖ₑ := by
        rw [← ofReal_norm,conjArray_norm,ofReal_norm]
      rw [pairWeight,Complex.ofReal_mul,enorm_mul,enorm_mul,enorm_mul,RCLike.enorm_conj,h₂,h₂,
        rawLength,rawLength,h₃]
      ring
    simp only [h₁] at hraw
    have h₂ : Measurable fun z : Space × Space => rawLength P.toScalarPair 0 Y x.1 z.1 *
        rawLength P.toScalarPair 1 (fun q θ => conjArray (Y' q θ)) x.1 z.2 :=
      (hm₁.comp measurable_fst).mul (hm₂.comp measurable_snd)
    rw [lintegral_mul_const _ h₂,Measure.volume_eq_prod,
      lintegral_prod_mul hm₁.aemeasurable hm₂.aemeasurable] at hraw
    intro h
    rw [h,ENNReal.top_mul (enorm_ne_zero.mpr hO)] at hraw
    exact hraw rfl
  have hK : 0 ≤ κ.single.K * P.spectral.c :=
    mul_nonneg (zero_le_one.trans κ.single.one_le_K) P.spectral.c_pos.le
  have hR : κ.single.K * P.spectral.c ≤ 2 * max 1 (max κ.A κ.K) * P.spectral.c := by
    have h₁ : κ.single.K ≤ max 1 (max κ.A κ.K) :=
      κ.single_le.trans ((le_max_right _ _).trans (le_max_right _ _))
    have h₂ := P.spectral.c_pos.le
    have h₃ := κ.single.one_le_K
    gcongr
    linarith
  have hsum : ∑' p : ℕ × ℕ, ENNReal.ofReal (scaleFactor P T i i' * C.size) *
      coefficientSize (d p.1 p.2) * ‖O x.1‖ₑ *
        (ENNReal.ofReal (4 * (κ.single.K * P.spectral.c) ^ p.1) *
          ENNReal.ofReal (4 * (κ.single.K * P.spectral.c) ^ p.2)) ≠ ⊤ := by
    have h₁ (p : ℕ × ℕ) : ENNReal.ofReal (scaleFactor P T i i' * C.size) *
        coefficientSize (d p.1 p.2) * ‖O x.1‖ₑ *
          (ENNReal.ofReal (4 * (κ.single.K * P.spectral.c) ^ p.1) *
            ENNReal.ofReal (4 * (κ.single.K * P.spectral.c) ^ p.2)) ≤
        ENNReal.ofReal (scaleFactor P T i i' * C.size) * ‖O x.1‖ₑ * 16 *
          (coefficientSize (d p.1 p.2) *
            ENNReal.ofReal ((2 * max 1 (max κ.A κ.K) * P.spectral.c) ^ (p.1 + p.2))) := by
      have h₂ : ENNReal.ofReal (4 * (κ.single.K * P.spectral.c) ^ p.1) *
          ENNReal.ofReal (4 * (κ.single.K * P.spectral.c) ^ p.2) ≤
          16 * ENNReal.ofReal ((2 * max 1 (max κ.A κ.K) * P.spectral.c) ^ (p.1 + p.2)) := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_ofNat 16,
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = 16 * (κ.single.K * P.spectral.c) ^ (p.1 + p.2) := by rw [pow_add]; ring
          _ ≤ _ := by gcongr
      refine (mul_le_mul' le_rfl h₂).trans_eq ?_
      ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h₁)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      enorm_ne_top) (by norm_num)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs)
  have hb := series_bound (μ₁ := (volume : Measure Space)) (μ₂ := (volume : Measure Space))
    (N := ℕ × ℕ) (E₁ := fun p => PiLp 2 fun _ : Fin p.1 → Fin 3 => EuclideanSpace ℂ a)
    (E₂ := fun p => PiLp 2 fun _ : Fin p.2 → Fin 3 => EuclideanSpace ℂ b)
    (fun p => ((scaleFactor P T i i' : ℝ) : ℂ) • capForm C (d p.1 p.2 x) (O x.1))
    (G₁ := fun p => capDensity P.toScalarPair 0 e i p.1 Y x.1)
    (G₂ := fun p => capDensity P.toScalarPair 1 e i' p.2 (fun q θ => conjArray (Y' q θ)) x.1)
    (H₁ := rawLength P.toScalarPair 0 Y x.1)
    (H₂ := rawLength P.toScalarPair 1 (fun q θ => conjArray (Y' q θ)) x.1)
    (fun p => (density_borel hY x.2).aestronglyMeasurable)
    (fun p => (density_borel hY₂ x.2).aestronglyMeasurable) hm₁.aemeasurable hm₂.aemeasurable
    (ρ₁ := fun p => ENNReal.ofReal (4 * (κ.single.K * P.spectral.c) ^ p.1))
    (ρ₂ := fun p => ENNReal.ofReal (4 * (κ.single.K * P.spectral.c) ^ p.2))
    (s := fun p => ENNReal.ofReal (scaleFactor P T i i' * C.size) * coefficientSize (d p.1 p.2) *
      ‖O x.1‖ₑ)
    (fun p ξ => density_raw hi x.2 ξ) (fun p ξ => density_raw hi' x.2 ξ) hH (fun p X₁ X₂ => ?_)
    hsum (V₁ := fun p => P.A 0 e i p.1 Y x.1)
    (V₂ := fun p => P.A 1 e i' p.2 (fun q θ => conjArray (Y' q θ)) x.1)
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
    (fun h p => cap_integral hY x.2 hi h) (fun h p => cap_integral hY₂ x.2 hi' h)
    (F := fun z => pairDensity G.phase (P.η 0) (P.η 1) P.spectral.v
      (separatedSymbol e T C i i' Y Y' O) x.1 z) (.of_forall fun z => density_expansion P hd x z)
  · refine hb.trans_eq (tsum_congr fun p => ?_)
    ring
  · have h₁ := capForm_le C (d p.1 p.2) x (O x.1) X₁ X₂
    rw [smul_apply,smul_apply,enorm_smul,ENNReal.ofReal_mul hr]
    have h₂ : ‖((scaleFactor P T i i' : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (scaleFactor P T i i') := by
      rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hr]
    rw [h₂]
    refine (mul_le_mul' le_rfl h₁).trans_eq ?_
    ring

end Expansion

end Curvature.Aggregation.CapTransfer
