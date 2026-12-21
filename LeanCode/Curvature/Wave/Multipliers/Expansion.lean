import Curvature.Wave.Multipliers.Constants
import Curvature.Wave.CompactSlices.Embedding
import Curvature.Sobolev.LocalTools

/-!
# Weak Leibniz formula on the real Euclidean completion

Use `Mixed.product_open` on the real Schwartz core. Every summand is
continuous from Hᵐ to L², so closure of weak derivatives gives the
formula for arbitrary classes. All L² terms use physical Lebesgue measure.

See `st:a3-linear-wave:multipliers`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Wave.Multipliers
open Sobolev Mixed

variable {d m q : ℕ}

abbrev Field (d m q : ℕ) := smoothBounded d m (Operator q)

/-- Slots beyond the order of the input are zero. Only the valid slots
occur in the expansion of a derivative of order at most m. -/
def coefficient (A : Field d m q) (β : MultiIndex d) : Coeff d q :=
  if h : β ∈ indices d m then smoothBounded.read ⟨β,h⟩ A else 0

def partialSlot (m : ℕ) (α : MultiIndex d) {q : ℕ} : H d q m →L[ℝ] Wave.L d q :=
  if h : α ∈ indices d m then partialL α (mem_indices.mp h) else 0

theorem coefficient_apply (A : Field d m q) {β : MultiIndex d} (hβ : β ∈ indices d m)
    (x : Eucl d) : coefficient A β x = derivs axis β (smoothBounded.field A) x := by
  rw [coefficient, dif_pos hβ]
  exact smoothBounded.read_apply _ _ _

theorem coefficient_zero (A : Field d m q) (x : Eucl d) :
    coefficient A 0 x = smoothBounded.field A x := by
  rw [coefficient_apply A (by simp : (0 : MultiIndex d) ∈ indices d m), derivs_zero]

theorem coefficient_norm (A : Field d m q) (β : MultiIndex d) : ‖coefficient A β‖ ≤ ‖A‖ := by
  by_cases h : β ∈ indices d m
  · apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro x
    rw [coefficient_apply A h]
    exact (smoothBounded.norm_le A).mp le_rfl ⟨β,h⟩ x
  · rw [coefficient, dif_neg h]
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro x
    change ‖(0 : Operator q)‖ ≤ ‖A‖
    exact norm_zero.trans_le (norm_nonneg A)

theorem partialSlot_bound (α : MultiIndex d) (u : H d q m) :
    ‖partialSlot m α u‖ ≤ ‖u‖ := by
  unfold partialSlot
  split
  · exact partialL_bound _ _ _
  · simp

theorem partialSlot_weak {α : MultiIndex d} (ha : α ∈ indices d m) (u : H d q m) :
    HasWeakPartial ⊤ α (physical m u) (partialSlot m α u) := by
  rw [partialSlot,dif_pos ha]
  exact partialL_weak _ _ _

/-- Zeroth-order multiplication, with values in physical L². -/
def productL (A : Field d m q) : H d q m →L[ℝ] Wave.L d q :=
  (multiply (coefficient A 0)).comp (physical m)

theorem productL_ae (A : Field d m q) (u : H d q m) :
    (productL A u : Eucl d → Eucl q) =ᵐ[volume]
      (fun x => smoothBounded.field A x (physical m u x)) := by
  filter_upwards [multiply_ae (coefficient A 0) (physical m u)] with x hx
  rw [productL, ContinuousLinearMap.comp_apply, hx, coefficient_zero]

/-- The full Cartesian expansion as one bounded operator on the input. -/
def expansion (A : Field d m q) (α : MultiIndex d) : H d q m →L[ℝ] Wave.L d q :=
  ∑ β ∈ subindices α, (binomial α β : ℝ) •
    (multiply (coefficient A β)).comp (partialSlot m (α-β))

theorem expansion_apply (A : Field d m q) (α : MultiIndex d) (u : H d q m) :
    expansion A α u = ∑ β ∈ subindices α, (binomial α β : ℝ) •
      multiply (coefficient A β) (partialSlot m (α-β) u) := by
  simp only [expansion, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]

theorem expansion_bound (A : Field d m q) (α : MultiIndex d) (u : H d q m) :
    ‖expansion A α u‖ ≤ 2 ^ (∑ j, α j) * (‖A‖ * ‖u‖) := by
  rw [expansion_apply, ← total_binomial, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact ((multiply (coefficient A β)).le_opNorm _).trans
    (mul_le_mul ((multiply_norm_le _).trans (coefficient_norm A β))
      (partialSlot_bound _ _) (norm_nonneg _) (norm_nonneg A))

private theorem expansion_core (A : Field d m q) {α : MultiIndex d} (ha : α ∈ indices d m)
    (φ : 𝓢(Eucl d, Eucl q)) :
    (expansion A α (Hs.ofRealSchwartz m φ) : Eucl d → Eucl q) =ᵐ[volume]
      derivs axis α (fun x => smoothBounded.field A x (φ x)) := by
  let u := Hs.ofRealSchwartz (m : ℝ) φ
  have he : (physical m u : Eucl d → Eucl q) =ᵐ[volume] φ := by
    rw [physical, Hs.realPhysical_ofSchwartz]
    exact φ.coeFn_toLp 2
  let F (β : MultiIndex d) :=
    (binomial α β : ℝ) • multiply (coefficient A β) (partialSlot m (α-β) u)
  have he' (β) (hβ : β ∈ subindices α) :
      (F β : Eucl d → Eucl q) =ᵐ[volume]
        fun x => binomial α β • (derivs axis β (smoothBounded.field A) x)
          (derivs axis (α-β) φ x) := by
    have hc : β ∈ indices d m := mem_indices.mpr
      ((Finset.sum_le_sum (fun i _ => mem_subindices.mp hβ i)).trans (mem_indices.mp ha))
    have hg : α-β ∈ indices d m := mem_indices.mpr
      ((Finset.sum_le_sum (fun i _ => Nat.sub_le (α i) (β i))).trans (mem_indices.mp ha))
    have hp : (partialSlot m (α-β) u : Eucl d → Eucl q) =ᵐ[volume] derivs axis (α-β) φ := by
      rw [partialSlot, dif_pos hg]
      exact partialL_ae (φ.smooth ⊤) he _ _
    refine (Lp.coeFn_smul (binomial α β : ℝ)
      (multiply (coefficient A β) (partialSlot m (α-β) u))).trans ?_
    filter_upwards [multiply_ae (coefficient A β) (partialSlot m (α-β) u), hp] with x hx h'
    rw [Pi.smul_apply, hx, h', coefficient_apply A hc, Nat.cast_smul_eq_nsmul]
  rw [expansion_apply]
  refine (Lp.coeFn_finsetSum (subindices α) F).trans ?_
  filter_upwards [(eventually_all_finset (subindices α)).mpr he'] with x hx
  have hh := product_open (ContinuousLinearMap.id ℝ (Operator q)) axis isOpen_univ
    (smoothBounded.represents A).1.contDiffOn (φ.smooth ⊤).contDiffOn α (mem_univ x)
  rw [Finset.sum_apply]
  exact (Finset.sum_congr rfl hx).trans hh.symm

private theorem product_core (A : Field d m q) {α : MultiIndex d} (ha : α ∈ indices d m)
    (φ : 𝓢(Eucl d, Eucl q)) :
    HasWeakPartial ⊤ α (productL A (Hs.ofRealSchwartz m φ)) (expansion A α (Hs.ofRealSchwartz m φ)) := by
  have hc : ContDiffOn ℝ m (fun x => smoothBounded.field A x (φ x))
      (⊤ : TopologicalSpace.Opens (Eucl d)) :=
    (((smoothBounded.represents A).1.clm_apply (φ.smooth ⊤)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
  have hw := (classical_weak hc α (mem_indices.mp ha)).1
  rw [← derivs_axis] at hw
  refine hw.congr (ae_restrict_of_ae ?_) (ae_restrict_of_ae (expansion_core A ha φ).symm)
  refine EventuallyEq.trans ?_ (productL_ae A (Hs.ofRealSchwartz m φ)).symm
  rw [physical, Hs.realPhysical_ofSchwartz]
  filter_upwards [φ.coeFn_toLp 2] with x hx
  rw [hx]

/-- Closure in both physical L² slots gives the weak product formula. -/
theorem product_weak (A : Field d m q) {α : MultiIndex d} (ha : α ∈ indices d m)
    (u : H d q m) : HasWeakPartial ⊤ α (productL A u) (expansion A α u) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp
    (Hs.dense_ofRealSchwartz (m : ℝ) u)
  have hw (n) : HasWeakPartial ⊤ α (productL A (v n)) (expansion A α (v n)) := by
    obtain ⟨φ,hφ⟩ := hv n
    rw [← hφ]
    exact product_core A ha φ
  have h (B : H d q m →L[ℝ] Wave.L d q) :
      TendstoLocalL2 ⊤ (fun n => (B (v n) : Eucl d → Eucl q)) atTop (B u) :=
    TendstoLocalL2.of_global (Lp.memLp _)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => B (v n)) (B u)).mp
        ((B.continuous.tendsto u).comp ht))
  exact HasWeakDeriv.closed hw (h (productL A)) (h (expansion A α))

end Curvature.Wave.Multipliers
