import Curvature.Aggregation.CapTransfer.PhysicalCap
import Curvature.Aggregation.CompactNormal.FirstAdjoint
import Curvature.Aggregation.OrientedGram.Mass

/-!
# The unordered pairs of a signed test

For Lemma `st:ff136-1:comparison`. Every cap field `V_ν` of a signed test belongs to `L²(dV)`, also
if the centre `ν` belongs to no separated pair. The number `2 Re ⟨V_ν,V_ν'⟩₁` depends only on the
unordered pair. For an order `o = (ν,ν')` of a separated pair the first adjoint gives
`|2 Re ⟨V_ν,V_ν'⟩₁ - (Re Z_o + Re Z_ō)| ≤ K_F W_o`. With `Re Z_o ≤ Re X_o + (2K_S+4K_G) W_o` for all
orders the sum over the unordered pairs is at most
`∑_o Re X_o + (K_F/2+2K_S+4K_G) ∑_o W_o`.
-/

open MeasureTheory Set
open scoped ComplexConjugate ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open Optical.NormalData (Event)
open OrientedGram (firstRow real_rows)
open PreparedPair (seedSymbol)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

/-- For real scalars the seed integral is the row `I[c₊F U(G)]` of the ordered identities. -/
theorem PairDatum.seed_row (d : PairDatum C κ) : d.I (seedSymbol d.phase d.f d.f) =
    d.I fun q z => firstRow d.phase d.F d.F q z 2 := by
  obtain ⟨-,hs,-,-⟩ := d.row_scalars
  exact d.I_congr fun q hq z h => (real_rows d.phase hs hs (q := q) ⟨hq,mem_univ _⟩
    (norm_pos_iff.mp (d.across hq h).2.1.2) (d.row_domain hq h).2).1

namespace SignedTest

variable (t : SignedTest C κ)

/-! ### The cap fields -/

/-- The cap fields are measurable for the volume of the slab. -/
theorem cap_measurable {ν : Sphere} (hν : ν ∈ t.system.Γ) :
    AEStronglyMeasurable (t.V ν) t.X.dV := by
  have d : Spectral.Datum (Spectral.annulus ((2:ℝ) ^ t.j)) t.h :=
    t.represents.datum.mono (t.system.cell_subset _)
  have hm : MeasurableSet (Icc (0:ℝ) t.S ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  have h₁ : ∀ᵐ q ∂t.X.dV, q ∈ Icc (0:ℝ) t.S ×ˢ (univ : Set Space) :=
    (Optical.PhaseSlab.slabVolume_carrier _).mono fun q hq => ⟨hq,mem_univ _⟩
  have h₂ : AEMeasurable (t.V ν) (t.X.dV.restrict (Icc (0:ℝ) t.S ×ˢ (univ : Set Space))) :=
    aemeasurable_restrict_of_measurable_subtype hm (t.X.V_borel (r := t.r) d hν)
  rw [Measure.restrict_eq_self_of_ae_mem h₁] at h₂
  exact h₂.aestronglyMeasurable

/-- The cap field of a centre whose cap does not meet `Ω` vanishes. -/
theorem cap_off {ν : Sphere} (hν : ν ∈ t.system.Γ) (h : ν ∉ t.system.centres t.Ω) (q : Event) :
    t.V ν q = 0 := by
  have d : Spectral.Datum (Spectral.annulus ((2:ℝ) ^ t.j)) t.h :=
    t.represents.datum.mono (t.system.cell_subset _)
  refine (t.X.V_apply (r := t.r) (ν := ν) (x := q) d).trans ?_
  refine (integral_congr_ae (.of_forall fun ξ => ?_)).trans (integral_zero _ _)
  change _ * ((t.system.η ν (unit ξ) : ℂ) * t.h ξ) = 0
  by_cases hξ : ξ ∈ t.support
  · have h₁ : unit ξ ∉ t.system.B ν := fun h' =>
      h (t.system.mem_centres.mpr ⟨hν,unit ξ,h',hξ.2⟩)
    rw [t.system.η_off hν h₁,Complex.ofReal_zero,zero_mul,mul_zero]
  · rw [t.represents.off ξ hξ,mul_zero,mul_zero]

/-- Every cap field belongs to `L²(dV;ℂ)`, also for a centre without a separated partner. -/
theorem cap_square {ν : Sphere} (hν : ν ∈ t.system.Γ) : MemLp (t.V ν) 2 t.X.dV := by
  by_cases h : ν ∈ t.system.centres t.Ω
  · exact ⟨t.cap_measurable hν,(t.field.cap_field
      { toSpectralChoice := t.choice, ν := ν, mem := h }).trans_lt ENNReal.ofReal_lt_top⟩
  · have h₁ : t.V ν = 0 := funext (t.cap_off hν h)
    rw [h₁]
    exact MemLp.zero

/-! ### The unordered pairs -/

theorem slabInner_conj (v w : Event → ℂ) : t.slabInner w v = conj (t.slabInner v w) := by
  rw [slabInner,slabInner,← integral_conj]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change w q * conj (v q) = conj (v q * conj (w q))
  rw [map_mul,Complex.conj_conj,mul_comm]

theorem slabInner_symm (v w : Event → ℂ) :
    2 * (t.slabInner v w).re = 2 * (t.slabInner w v).re := by
  rw [t.slabInner_conj v w,Complex.conj_re]

/-- The number `2 Re ⟨V_ν,V_ν'⟩₁` of an unordered pair `{ν,ν'}`. -/
def capPair : Sym2 Sphere → ℝ :=
  Sym2.lift ⟨fun ν ν' => 2 * (t.slabInner (t.V ν) (t.V ν')).re,
    fun _ _ => t.slabInner_symm _ _⟩

theorem capPair_mk (ν ν' : Sphere) :
    t.capPair s(ν,ν') = 2 * (t.slabInner (t.V ν) (t.V ν')).re := rfl

/-- The first adjoint for the pair of an order `o ∈ 𝒟`. The two seeds are `Z_o` and `Z_ō`. -/
theorem pair_difference {K : ℝ} {o : Sphere × Sphere} (ho : o ∈ t.orders)
    (h : FirstAdjoint K (t.datum ho)) :
    |t.capPair s(o.1,o.2) - ((t.Z o).re + (t.Z o.swap).re)| ≤ K * t.W o := by
  have h₁ : (t.datum ho).sym (fun d => d.I (seedSymbol d.phase d.f d.f)) =
      (t.Z o).re + (t.Z o.swap).re := by
    rw [PairDatum.sym,PairDatum.seed_row,PairDatum.seed_row]
    rfl
  have h₂ := h.bound
  rw [h₁] at h₂
  exact h₂.trans_eq (mul_assoc _ _ _)

/-- The comparison of one unordered pair with the rows of its two orders. -/
theorem pair_comparison {K L : ℝ} {o : Sphere × Sphere} (ho : o ∈ t.orders)
    (h : FirstAdjoint K (t.datum ho))
    (h' : ∀ o ∈ t.orders, (t.Z o).re ≤ (t.crossRow o).re + L * t.W o) :
    t.capPair s(o.1,o.2) ≤
      (t.crossRow o).re + (t.crossRow o.swap).re + (K + 2 * L) * t.W o := by
  have h₁ := (abs_le.mp (t.pair_difference ho h)).2
  have h₂ := h' o ho
  have h₃ := h' o.swap (t.orders_spec.2.2.1 o ho)
  rw [← (t.weight_symm ho).2] at h₃
  linarith

/-- The sum over the unordered pairs. -/
theorem comparison_of {K L : ℝ} (h : ∀ d : PairDatum C κ, FirstAdjoint K d)
    (h' : ∀ o ∈ t.orders, (t.Z o).re ≤ (t.crossRow o).re + L * t.W o) :
    ∑ P ∈ t.pairs, t.capPair P ≤
      ∑ o ∈ t.orders, (t.crossRow o).re + (K / 2 + L) * ∑ o ∈ t.orders, t.W o := by
  have h₁ : ∑ o ∈ t.orders, t.capPair s(o.1,o.2) = 2 * ∑ P ∈ t.pairs, t.capPair P := by
    refine (CapSystem.sum_orderedPairs (K := t.system) (Ω := t.Ω)
      (fun ν ν' => t.capPair s(ν,ν')) fun ν ν' => congrArg t.capPair Sym2.eq_swap).trans ?_
    rw [nsmul_eq_mul,Nat.cast_ofNat]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun P _ => ?_)
    induction P with
    | h a b => rfl
  have h₂ : ∑ o ∈ t.orders, (t.crossRow o.swap).re = ∑ o ∈ t.orders, (t.crossRow o).re :=
    Finset.sum_nbij' Prod.swap Prod.swap (fun o ho => t.orders_spec.2.2.1 o ho)
      (fun o ho => t.orders_spec.2.2.1 o ho) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have h₃ := Finset.sum_le_sum fun o ho => t.pair_comparison ho (h (t.datum ho)) h'
  rw [h₁,Finset.sum_add_distrib,Finset.sum_add_distrib,h₂,← Finset.mul_sum] at h₃
  linarith

end SignedTest

/-- Lemma `st:ff136-1:comparison` from the first adjoint and the ordered comparison with the angular
gradient. The constants of these two results are fixed before the test. -/
theorem summed_comparison_of {K_F K_S K_G : ℝ}
    (hF : ∀ d : PairDatum C κ, FirstAdjoint K_F d)
    (hG : ∀ t : SignedTest C κ, ∀ o ∈ t.orders,
      (t.Z o).re ≤ (t.crossRow o).re + (2 * K_S + 4 * K_G) * t.W o) (t : SignedTest C κ) :
    (∀ ν ∈ t.system.Γ, MemLp (t.V ν) 2 t.X.dV) ∧ ∑ P ∈ t.pairs, t.capPair P ≤
      ∑ o ∈ t.orders, (t.crossRow o).re +
        (K_F / 2 + 2 * K_S + 4 * K_G) * ∑ o ∈ t.orders, t.W o := by
  refine ⟨fun ν hν => t.cap_square hν,(t.comparison_of hF (hG t)).trans_eq ?_⟩
  ring

end Curvature.Aggregation
