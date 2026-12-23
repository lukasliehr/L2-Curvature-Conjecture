import Curvature.Aggregation.SpectralSum.Measures

/-!
# The signed cap hypothesis for the physical error

Definition `st:fd147-1:signed-test`. For all `m, j ≥ 0`, every macrocap `Ω` and every Borel datum on
its annular sector the cap fields `V_ν`, `ν ∈ Γ(Ω)`, belong to `L²(dV)`, and the sum of
`2 Re ⟨V_ν,V_ν'⟩` over the separated two-element subsets of `Γ(Ω)` is at most
`C_TP e_m² ‖h‖²`. The products are absolutely integrable, the pairing is linear in its first entry
and an empty sum is zero. The membership in `L²(dV)` follows from field (2) of the datum.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PhysicalData

open Angular (Space Sphere)
open Spectral (Datum annulus)
open SpectralSum (SmoothAmp closedSlab)

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B} {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η)

/-- The pairing `⟨F,G⟩ = ∫ F conj(G) dV`, linear in the first entry. -/
def bulkPair (F G : ℝ × Space → ℂ) : ℂ := ∫ x, F x * conj (G x) ∂D.dV

theorem bulkPair_conj (F G : ℝ × Space → ℂ) : D.bulkPair G F = conj (D.bulkPair F G) := by
  rw [bulkPair,bulkPair,← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_mul,Complex.conj_conj,mul_comm]

theorem bulkPair_symm (F G : ℝ × Space → ℂ) :
    2 * (D.bulkPair F G).re = 2 * (D.bulkPair G F).re := by
  rw [D.bulkPair_conj F G,Complex.conj_re]

/-- The products are absolutely integrable. -/
theorem bulkPair_integrable {F G : ℝ × Space → ℂ} (hF : MemLp F 2 D.dV) (hG : MemLp G 2 D.dV) :
    Integrable (fun x => F x * conj (G x)) D.dV :=
  hF.integrable_mul hG.star

/-- The pairing is linear in the first entry. -/
theorem bulkPair_linear {F F' G : ℝ × Space → ℂ} (hF : MemLp F 2 D.dV) (hF' : MemLp F' 2 D.dV)
    (hG : MemLp G 2 D.dV) (z w : ℂ) : D.bulkPair (fun x => z * F x + w * F' x) G =
      z * D.bulkPair F G + w * D.bulkPair F' G := by
  rw [bulkPair,bulkPair,bulkPair,← integral_const_mul,← integral_const_mul,
    ← integral_add ((D.bulkPair_integrable hF hG).const_mul z)
      ((D.bulkPair_integrable hF' hG).const_mul w)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  ring

/-- The number `2 Re ⟨V_ν,V_ν'⟩` of an unordered pair. -/
def capPair (j m : ℕ) (h : Space → ℂ) : Sym2 Sphere → ℝ :=
  Sym2.lift ⟨fun ν ν' => 2 * (D.bulkPair (D.V j m h ν) (D.V j m h ν')).re,
    fun _ _ => D.bulkPair_symm _ _⟩

theorem capPair_mk (j m : ℕ) (h : Space → ℂ) (ν ν' : Sphere) : D.capPair j m h s(ν,ν') =
    2 * (∫ x, D.V j m h ν x * conj (D.V j m h ν' x) ∂D.dV).re := rfl

/-- Definition `st:fd147-1:signed-test` for the datum and the constant `C_TP ≥ 0`. -/
structure SignedTest (CTP : ℝ) : Prop where
  nonneg : 0 ≤ CTP
  memLp : ∀ (m j : ℕ) (k : Fin C.caps.K₀) (h : Space → ℂ),
    Datum ((D.system j).cell ((D.system j).Ω k)) h →
      ∀ ν ∈ (D.system j).centres ((D.system j).Ω k), MemLp (D.V j m h ν) 2 D.dV
  pairs : ∀ (m j : ℕ) (k : Fin C.caps.K₀) (h : Space → ℂ),
    Datum ((D.system j).cell ((D.system j).Ω k)) h →
      ∑ z ∈ (D.system j).separatedPairs ((D.system j).Ω k), D.capPair j m h z ≤
        CTP * D.e m ^ 2 * (eLpNorm h 2 volume).toReal ^ 2

variable {D}

/-- A larger constant is allowed. -/
theorem SignedTest.mono {CTP CTP' : ℝ} (T : D.SignedTest CTP) (hC : CTP ≤ CTP') :
    D.SignedTest CTP' where
  nonneg := T.nonneg.trans hC
  memLp := T.memLp
  pairs m j k h d := (T.pairs m j k h d).trans (by gcongr)

/-- The absolute integrability of the products in the test. -/
theorem SignedTest.integrable {CTP : ℝ} (T : D.SignedTest CTP) {m j : ℕ} {k : Fin C.caps.K₀}
    {h : Space → ℂ} (d : Datum ((D.system j).cell ((D.system j).Ω k)) h) {ν ν' : Sphere}
    (hν : ν ∈ (D.system j).centres ((D.system j).Ω k))
    (hν' : ν' ∈ (D.system j).centres ((D.system j).Ω k)) :
    Integrable (fun x => D.V j m h ν x * conj (D.V j m h ν' x)) D.dV :=
  D.bulkPair_integrable (T.memLp m j k h d ν hν) (T.memLp m j k h d ν' hν')

variable (D)

/-- The sum over both orderings of the separated pairs is the sum over the two-element subsets. -/
theorem ordered_sum (j m : ℕ) (h : Space → ℂ) (Ω : Set Sphere) :
    ∑ o ∈ (D.system j).orderedPairs Ω, (D.bulkPair (D.V j m h o.1) (D.V j m h o.2)).re =
      ∑ z ∈ (D.system j).separatedPairs Ω, D.capPair j m h z := by
  have h1 := CapSystem.sum_orderedPairs (K := D.system j) (Ω := Ω)
    (fun ν ν' => (D.bulkPair (D.V j m h ν) (D.V j m h ν')).re) fun ν ν' => by
      rw [D.bulkPair_conj (D.V j m h ν') (D.V j m h ν),Complex.conj_re]
  rw [h1,Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  induction z with
  | h a b => exact nsmul_eq_mul _ _

/-- The cap fields are continuous on the closed slab. -/
theorem cap_continuous {m j : ℕ} {h : Space → ℂ} (d : Datum (annulus (2^j)) h) {ν : Sphere}
    (hν : ν ∈ (D.system j).Γ) : ContinuousOn (D.V j m h ν) (closedSlab S) :=
  (D.synth_regular (δ := 2^j/2) (A := 2*2^j) (by positivity) (D.amplitude_smooth m).ofReal
    ((D.system j).weighted_datum hν d)).1.continuousOn

/-- For `η ≤ η_sym` the cap fields belong to `L²(dV)` by the individual bounds of field (2). -/
theorem cap_memLp (hη : η ≤ C.tests.ηsym) {m j : ℕ} {k : Fin C.caps.K₀} {h : Space → ℂ}
    (d : Datum ((D.system j).cell ((D.system j).Ω k)) h) {ν : Sphere}
    (hν : ν ∈ (D.system j).centres ((D.system j).Ω k)) : MemLp (D.V j m h ν) 2 D.dV :=
  ⟨(D.slab_aesm (D.cap_continuous (d.mono ((D.system j).cell_subset _))
    ((D.system j).mem_centres.mp hν).1)).2,
    ((D.bounds hη).caps j m k h d ν hν).trans_lt ENNReal.ofReal_lt_top⟩

end Curvature.Aggregation.PhysicalData
