import Curvature.Weighted.Cutoff
import Curvature.Weighted.Holder
import Curvature.Sobolev.Multinomial
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weighted Cartesian derivatives on an open set

Definition 5.8, `st:weighted:spaces` (part01.tex, lines 7685–7785).
We use total representatives on Euclidean space and the restriction of
Lebesgue volume to the open set. All choices of a weak derivative agree
a.e. there. The zeroth entry is the representative itself.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Weighted

abbrev Region := Opens X
abbrev Index := Sobolev.MultiIndex 3
abbrev JetIndex (s : ℕ) := ↥(Sobolev.indices 3 s)
abbrev Array (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := EuclideanSpace 𝕜 (Fin n)

def degree (α : Index) := ∑ i, α i

theorem mem_indices {α : Index} {s : ℕ} : α ∈ Sobolev.indices 3 s ↔ degree α ≤ s :=
  Sobolev.mem_indices

@[simp] theorem degree_zero : degree 0 = 0 := by simp [degree]

theorem degree_eq_zero {α : Index} : degree α = 0 ↔ α = 0 := by
  simp [degree, funext_iff]

def zeroIndex (s : ℕ) : JetIndex s := ⟨0, mem_indices.mpr (by simp)⟩

@[simp] theorem zeroIndex_val (s : ℕ) : (zeroIndex s).val = 0 := rfl

theorem jetIndex_zero (α : JetIndex 0) : α = zeroIndex 0 :=
  Subtype.ext (degree_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_indices.mp α.property)))

def ball (ρ : ℝ) : Region := ⟨{x | ‖x‖ < ρ}, isOpen_lt continuous_norm continuous_const⟩

def exterior (ρ : ℝ) : Region := ⟨{x | ρ < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩

def weight (x : X) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

theorem weight_pos (x : X) : 0 < weight x := Real.sqrt_pos.mpr (by positivity)

theorem weight_smooth : ContDiff ℝ ∞ weight :=
  (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun _ => by dsimp; positivity)

theorem weight_ge_one (x : X) : 1 ≤ weight x := by
  apply Real.one_le_sqrt.mpr
  exact le_add_of_nonneg_right (sq_nonneg _)

def exponent (δ : ℝ) (α : Index) : ℝ := (degree α : ℝ) - δ - 3 / 2

def factor (δ : ℝ) (α : Index) (x : X) : ℝ := weight x ^ exponent δ α

theorem factor_pos (δ : ℝ) (α : Index) (x : X) : 0 < factor δ α x :=
  Real.rpow_pos_of_pos (weight_pos x) _

theorem factor_smooth (δ : ℝ) (α : Index) : ContDiff ℝ ∞ (factor δ α) :=
  weight_smooth.rpow_const_of_ne fun x => (weight_pos x).ne'

theorem invFactor_continuous (δ : ℝ) (α : Index) :
    Continuous (fun x => (factor δ α x)⁻¹) :=
  (factor_smooth δ α).continuous.inv₀ fun x => (factor_pos δ α x).ne'

theorem factor_sq (δ : ℝ) (α : Index) (x : X) :
    factor δ α x ^ 2 = weight x ^ (2 * exponent δ α) := by
  rw [two_mul, Real.rpow_add (weight_pos x), sq]
  rfl

/-- Borel volume, restricted before forming any classes. -/
abbrev vol (Ω : Region) : Measure X := volume.restrict (Ω : Set X)

variable {E : Type*} [NormedAddCommGroup E] {Ω : Region} {s : ℕ}
    {f g u : X → E} {α : Index}

/-- Local L² on the open domain, including the empty domain. -/
def LocalL2 (Ω : Region) (f : X → E) : Prop :=
  ∀ C ⊆ (Ω : Set X), IsCompact C → MemLp f 2 (volume.restrict C)

theorem LocalL2.locallyIntegrable (h : LocalL2 Ω f) :
    LocallyIntegrableOn f (Ω : Set X) volume := by
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun C hc hC => ?_
  haveI : IsFiniteMeasure (volume.restrict C) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
  exact (h C hc hC).integrable (by norm_num)

theorem LocalL2.aestronglyMeasurable (h : LocalL2 Ω f) : AEStronglyMeasurable f (vol Ω) :=
  h.locallyIntegrable.aestronglyMeasurable

theorem LocalL2.congr (h : LocalL2 Ω f) (he : f =ᵐ[vol Ω] g) : LocalL2 Ω g :=
  fun C hc hC => (h C hc hC).ae_eq (he.filter_mono
    (ae_mono (Measure.restrict_mono_set _ hc)))

theorem LocalL2.iff_square (Ω : Region) (f : X → E) :
    LocalL2 Ω f ↔ AEStronglyMeasurable f (vol Ω) ∧
      ∀ C ⊆ (Ω : Set X), IsCompact C → IntegrableOn (fun x => ‖f x‖ ^ 2) C volume := by
  constructor
  · intro h
    exact ⟨h.aestronglyMeasurable, fun C hc hC =>
      (memLp_two_iff_integrable_sq_norm (h C hc hC).1).mp (h C hc hC)⟩
  · rintro ⟨hm, hi⟩ C hc hC
    exact (memLp_two_iff_integrable_sq_norm
      (hm.mono_measure (Measure.restrict_mono_set _ hc))).mpr (hi C hc hC)

variable [NormedSpace ℝ E]

/-- A fixed weak derivative, selected only up to the restricted a.e. relation. -/
def derivative (Ω : Region) (α : Index) (f : X → E) : X → E := by
  classical
  exact if α = 0 then f else
    if h : ∃ g, Sobolev.HasWeakPartial Ω α f g then h.choose else 0

@[simp] theorem derivative_zero (Ω : Region) (f : X → E) : derivative Ω 0 f = f := by
  simp [derivative]

theorem derivative_spec (h : Sobolev.HasWeakPartial Ω α f g) :
    Sobolev.HasWeakPartial Ω α f (derivative Ω α f) := by
  classical
  by_cases h0 : α = 0
  · subst α
    rw [derivative_zero, Sobolev.HasWeakPartial, Sobolev.coordinateDirections_zero]
    exact Sobolev.HasWeakDeriv.refl (Sobolev.HasWeakDeriv.source h)
  · have he : ∃ g, Sobolev.HasWeakPartial Ω α f g := ⟨_, h⟩
    rw [derivative, if_neg h0, dif_pos he]
    exact he.choose_spec

theorem derivative_unique [CompleteSpace E] (h : Sobolev.HasWeakPartial Ω α f g) :
    derivative Ω α f =ᵐ[vol Ω] g :=
  Sobolev.HasWeakDeriv.unique (derivative_spec h) h

/-- Local weak derivatives are indexed by multi-indices, each counted once. -/
structure LocalSobolev (Ω : Region) (s : ℕ) (f : X → E) : Prop where
  localL2 : LocalL2 Ω f
  exists_deriv : ∀ α : JetIndex s, ∃ g, LocalL2 Ω g ∧ Sobolev.HasWeakPartial Ω α.val f g

theorem LocalSobolev.weak (h : LocalSobolev Ω s f) (α : JetIndex s) :
    Sobolev.HasWeakPartial Ω α.val f (derivative Ω α.val f) := by
  obtain ⟨_, _, hd⟩ := h.exists_deriv α
  exact derivative_spec hd

theorem LocalSobolev.congr (h : LocalSobolev Ω s f) (he : f =ᵐ[vol Ω] g) :
    LocalSobolev Ω s g where
  localL2 := h.localL2.congr he
  exists_deriv α := by
    obtain ⟨u, hu, hd⟩ := h.exists_deriv α
    exact ⟨u, hu, Sobolev.HasWeakDeriv.congr hd he EventuallyEq.rfl⟩

theorem localSobolev_zero : LocalSobolev Ω 0 f ↔ LocalL2 Ω f := by
  refine ⟨fun h => h.localL2, fun h => ⟨h, ?_⟩⟩
  intro α
  refine ⟨f, h, ?_⟩
  rw [jetIndex_zero α, zeroIndex_val, Sobolev.HasWeakPartial, Sobolev.coordinateDirections_zero]
  exact Sobolev.HasWeakDeriv.refl h.locallyIntegrable

variable [CompleteSpace E]

theorem LocalSobolev.derivative_local (h : LocalSobolev Ω s f) (α : JetIndex s) :
    LocalL2 Ω (derivative Ω α.val f) := by
  obtain ⟨u, hu, hd⟩ := h.exists_deriv α
  exact hu.congr (derivative_unique hd).symm

theorem LocalSobolev.derivative_congr (h : LocalSobolev Ω s f) (he : f =ᵐ[vol Ω] g)
    (α : JetIndex s) : derivative Ω α.val f =ᵐ[vol Ω] derivative Ω α.val g :=
  (derivative_unique (Sobolev.HasWeakDeriv.congr (h.weak α) he EventuallyEq.rfl)).symm

end Curvature.Weighted
