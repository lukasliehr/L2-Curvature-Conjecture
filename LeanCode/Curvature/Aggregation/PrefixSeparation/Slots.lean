import Curvature.Aggregation.PrefixSeparation.Notation

/-!
# The Fourier slots of an ordered cap pair

Definition `st:fd147-3:pair-notation`, the complex cap integrals. At a point of the closed slab
where the symbols are bounded in the angle, an entry of the ray cap in the first slot is the
absolutely convergent integral of `e^{iλu_ω} η_ν (Y ⊗ w_ν^{⊗k}) h_a` in `dξ`. The entry of the
second slot for the symbol `Z` is the one of `conj(e^{iλ'u_ω'}) η_ν' (Z ⊗ w_ν'^{⊗k}) conj h_a`, with
`Z` itself. The product of two entries is the section of the pairing with the phase
`Φ = λu_ω-λ'u_ω'` and the datum product `η_ν η_ν' h₀(ξ) conj h₀(ξ')`.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PairChoice

open Angular (Space Sphere σ)
open CapInputs (pairDensity pairSection pairWeight)
open CapInputs.Point (amplitude)
open CapTransfer (conjArray conjArray_measurable conjArray_norm)
open Initial.Differentiate (unit)
open Optical
open Optical.NormalData (Event)
open PrefixData (cap_polar)
open TransportCap (SliceFrame)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    (o : PairChoice X) {ι κ : Type*} [Fintype ι] [Fintype κ] (e : SliceFrame X.datum.slab)

/-- The entry `Y_i ∏_n w_σ(I_n)` of the symbol followed by `k` increments
`w_σ = √Λ(N_ω-N_σ)`. -/
def entry (m : Fin 2) (k : ℕ) (Y : Event → Sphere → EuclideanSpace ℂ ι) (q : Event) (ω : Sphere)
    (i : ι) (I : Fin k → Fin 3) : ℂ :=
  Y q ω i * ((∏ n, e.vector q (√o.Λ • (X.N q ω - X.N q (o.ν m))) (I n) : ℝ) : ℂ)

/-- The density `e^{iλu_ω} η_σ(ω) (Y ⊗ w_σ^{⊗k}) h_a(ξ)` at `ξ = λω`, with
`h_a = (λ/Λ)^a h₀`. -/
def slotDensity (m : Fin 2) (a : ℤ) (k : ℕ) (Y : Event → Sphere → EuclideanSpace ℂ ι) (q : Event)
    (i : ι) (I : Fin k → Fin 3) (ξ : Space) : ℂ :=
  Complex.exp (Complex.I * ↑(‖ξ‖ * X.phase.phase (unit ξ) q)) *
    ((o.weight m (unit ξ) : ℂ) * o.entry e m k Y q (unit ξ) i I *
      ((((‖ξ‖ / o.Λ) ^ a : ℝ) : ℂ) * o.h ξ))

/-- The density `conj(e^{iλu_ω}) η_ν'(ω) (Z ⊗ w_ν'^{⊗k}) conj(h_a(ξ))` of the second slot. -/
def conjDensity (a : ℤ) (k : ℕ) (Z : Event → Sphere → EuclideanSpace ℂ ι) (q : Event) (i : ι)
    (I : Fin k → Fin 3) (ξ : Space) : ℂ :=
  conj (Complex.exp (Complex.I * ↑(‖ξ‖ * X.phase.phase (unit ξ) q))) *
    ((o.weight 1 (unit ξ) : ℂ) * o.entry e 1 k Z q (unit ξ) i I *
      ((((‖ξ‖ / o.Λ) ^ a : ℝ) : ℂ) * conj (o.h ξ)))

theorem datum_origin : o.h 0 = 0 :=
  (o.datum.mono ((X.system o.j).cell_subset _)).origin CapSystem.annulus_two

omit [Fintype ι] in
/-- The density of the second slot for `Z` is the conjugate of the one of a cap for `conj Z`. -/
theorem conj_density (a : ℤ) (k : ℕ) (Z : Event → Sphere → EuclideanSpace ℂ ι) (q : Event) (i : ι)
    (I : Fin k → Fin 3) (ξ : Space) :
    conj (o.slotDensity e 1 a k (fun q ω => conjArray (Z q ω)) q i I ξ) =
      o.conjDensity e a k Z q i I ξ := by
  have h : conj (o.entry e 1 k (fun q ω => conjArray (Z q ω)) q (unit ξ) i I) =
      o.entry e 1 k Z q (unit ξ) i I := by
    rw [entry,map_mul,Complex.conj_ofReal]
    exact congrArg (· * _) (Complex.conj_conj _)
  rw [slotDensity,conjDensity,map_mul,map_mul,map_mul,map_mul,h,Complex.conj_ofReal,
    Complex.conj_ofReal]

section Frequency

variable {K : ℝ} (hK : X.ComparedAt K) (hc : ∀ m, (o.cap m).Chord K) {q : Event}
    (hq : q.1 ∈ Icc 0 S)
include hq

/-- The entries of a ray cap as absolutely convergent integrals in the frequency. -/
theorem rayCap_frequency (m : Fin 2) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ)
    {Y : Event → Sphere → EuclideanSpace ℂ ι}
    (hY : Measurable (((Icc 0 S ×ˢ univ) ×ˢ o.B m).restrict (Function.uncurry Y)))
    {M : ℝ} (hM : ∀ ω ∈ o.B m, ‖Y q ω‖ ≤ M) (i : ι) (I : Fin k → Fin 3) :
    Integrable (o.slotDensity e m a k Y q i I) ∧
      o.rayCap hK hc e m a k Y q i I = ∫ ξ, o.slotDensity e m a k Y q i I ξ := by
  let b := o.centreCap hK hc m
  have hB : b.cap = o.B m := (o.centreCap_spec hK hc m).2.2.2.2.1
  have hY' : (b.capData.operator e).Borel Y := by
    change Measurable (((Icc 0 S ×ˢ univ) ×ˢ b.cap).restrict (Function.uncurry Y))
    rw [hB]
    exact hY
  obtain ⟨h₁,h₂,-⟩ := cap_polar b e ha k hY' hq (M := M) fun ω hω => hM ω (hB ▸ hω)
  let L : (PiLp 2 fun _ : Fin k → Fin 3 => EuclideanSpace ℂ ι) →L[ℂ] ℂ :=
    (EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).comp
      (PiLp.proj 2 (fun _ : Fin k → Fin 3 => EuclideanSpace ℂ ι) I)
  have h₃ (ξ : Space) : L (Spectral.integrand (fun ω => X.phase.phase ω q)
      (amplitude (b.capData.operator e) k Y q) (b.h a) ξ) = o.slotDensity e m a k Y q i I ξ := by
    by_cases hξ : ξ = 0
    · rw [hξ,Spectral.integrand_origin,map_zero,slotDensity,o.datum_origin]
      simp only [mul_zero]
    · rw [Spectral.integrand_apply _ _ _ hξ,map_smul]
      change Complex.exp _ * ((((‖ξ‖ / o.Λ) ^ a : ℝ) : ℂ) * o.h ξ) *
        ((o.weight m (unit ξ) : ℂ) * (((∏ n, e.vector q
          (√o.Λ • (X.N q (unit ξ) - X.N q (o.ν m))) (I n) : ℝ) : ℂ) * Y q (unit ξ) i)) = _
      rw [slotDensity,entry]
      ring
  refine ⟨(L.integrable_comp h₁).congr (.of_forall h₃),?_⟩
  refine Eq.trans ?_ (integral_congr_ae (.of_forall h₃))
  refine Eq.trans ?_ (L.integral_comp_comm h₁).symm
  exact congrArg L h₂

/-- The entries of the second slot for the symbol `Z`. The integrand contains `Z conj h₀`. -/
theorem conjCap_frequency {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ)
    {Z : Event → Sphere → EuclideanSpace ℂ ι}
    (hZ : Measurable (((Icc 0 S ×ˢ univ) ×ˢ o.B 1).restrict (Function.uncurry Z)))
    {M : ℝ} (hM : ∀ ω ∈ o.B 1, ‖Z q ω‖ ≤ M) (i : ι) (I : Fin k → Fin 3) :
    Integrable (o.conjDensity e a k Z q i I) ∧
      o.conjCap hK hc e a k Z q i I = ∫ ξ, o.conjDensity e a k Z q i I ξ := by
  obtain ⟨h₁,h₂⟩ := o.rayCap_frequency e hK hc hq 1 ha k (Y := fun q ω => conjArray (Z q ω))
    (conjArray_measurable.comp hZ) (fun ω hω => (conjArray_norm _).trans_le (hM ω hω)) i I
  have h₃ : (fun ξ => conj (o.slotDensity e 1 a k (fun q ω => conjArray (Z q ω)) q i I ξ)) =
      o.conjDensity e a k Z q i I := funext fun ξ => o.conj_density e a k Z q i I ξ
  refine ⟨h₃ ▸ Complex.conjCLE.toContinuousLinearMap.integrable_comp h₁,?_⟩
  refine (congrArg conj h₂).trans (integral_conj.symm.trans ?_)
  rw [h₃]

/-- The product of an entry of the first slot and an entry of the second one is the section of the
pairing of the two caps. Its phase is `Φ = λu_ω-λ'u_ω'`, and both slots use the datum `h₀`, each
with its own weight. -/
theorem slots_pairing {a a' : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (ha' : a' ∈ Icc (-2:ℤ) 1) (k k' : ℕ)
    {Y : Event → Sphere → EuclideanSpace ℂ ι} {Z : Event → Sphere → EuclideanSpace ℂ κ}
    (hY : Measurable (((Icc 0 S ×ˢ univ) ×ˢ o.B 0).restrict (Function.uncurry Y)))
    (hZ : Measurable (((Icc 0 S ×ˢ univ) ×ˢ o.B 1).restrict (Function.uncurry Z)))
    {M M' : ℝ} (hM : ∀ ω ∈ o.B 0, ‖Y q ω‖ ≤ M) (hM' : ∀ ω ∈ o.B 1, ‖Z q ω‖ ≤ M')
    (i : ι) (I : Fin k → Fin 3) (l : κ) (J : Fin k' → Fin 3) :
    let B : Event → Space × Space → ℂ := fun q z =>
      (((‖z.1‖ / o.Λ) ^ a * (‖z.2‖ / o.Λ) ^ a' : ℝ) : ℂ) *
        (o.entry e 0 k Y q (unit z.1) i I * o.entry e 1 k' Z q (unit z.2) l J)
    Integrable (pairDensity X.phase (o.weight 0) (o.weight 1) o.h B q) ∧
      o.rayCap hK hc e 0 a k Y q i I * o.conjCap hK hc e a' k' Z q l J =
        pairSection X.phase (o.weight 0) (o.weight 1) o.h B q := by
  intro B
  obtain ⟨h₁,h₂⟩ := o.rayCap_frequency e hK hc hq 0 ha k hY hM i I
  obtain ⟨h₃,h₄⟩ := o.conjCap_frequency e hK hc hq ha' k' hZ hM' l J
  have h (z : Space × Space) : o.slotDensity e 0 a k Y q i I z.1 *
      o.conjDensity e a' k' Z q l J z.2 =
        pairDensity X.phase (o.weight 0) (o.weight 1) o.h B q z := by
    have h₅ : Complex.exp (Complex.I * ↑(Canonical.Φ X.phase q (unit z.1) (unit z.2) ‖z.1‖
        ‖z.2‖)) = Complex.exp (Complex.I * ↑(‖z.1‖ * X.phase.phase (unit z.1) q)) *
          conj (Complex.exp (Complex.I * ↑(‖z.2‖ * X.phase.phase (unit z.2) q))) := by
      rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
      congr 1
      simp only [Canonical.Φ]
      push_cast
      ring
    rw [pairDensity,h₅,slotDensity,conjDensity,pairWeight]
    simp only [B]
    push_cast
    ring
  refine ⟨(h₁.mul_prod h₃).congr (.of_forall h),?_⟩
  rw [h₂,h₄,pairSection,← integral_prod_mul]
  exact integral_congr_ae (.of_forall h)

end Frequency

end Curvature.Aggregation.PairChoice
