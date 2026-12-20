import Curvature.Sobolev.Fourier
import Curvature.Sobolev.WeakDerivative

/-!
# Coordinate weak derivatives and essential support

The open set is retained for local integrability, equality of representatives
and the essential support. Derivative arrays have the Euclidean product norm.
These are the conventions of `st:fourier:conventions` (1)–(3) and (5).
-/

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped Distributions

namespace Curvature.Sobolev

section Support
variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [Zero E]
    {Ω : Opens X} {μ : Measure X} {f g : X → E}

/-- Largest open subset of the domain on which a class vanishes almost everywhere. -/
def zeroRegion (μ : Measure X) (Ω : Opens X) (f : X → E) : Set X :=
  ⋃ U ∈ {U : Set X | IsOpen U ∧ U ⊆ Ω ∧ f =ᵐ[μ.restrict U] 0}, U

/-- Essential support relative to an open set. -/
def essSupport (μ : Measure X) (Ω : Opens X) (f : X → E) : Set X :=
  (Ω : Set X) \ zeroRegion μ Ω f

theorem isOpen_zeroRegion : IsOpen (zeroRegion μ Ω f) :=
  isOpen_biUnion fun _ h ↦ h.1

theorem zeroRegion_subset : zeroRegion μ Ω f ⊆ Ω :=
  iUnion₂_subset fun _ h ↦ h.2.1

/-- The countable subcover is needed before passing to the union of null sets. -/
theorem ae_zero_zeroRegion [SecondCountableTopology X] :
    f =ᵐ[μ.restrict (zeroRegion μ Ω f)] 0 := by
  let I := {U : Set X | IsOpen U ∧ U ⊆ Ω ∧ f =ᵐ[μ.restrict U] 0}
  obtain ⟨T, hT, hc, he⟩ :=
    isOpen_biUnion_countable I (fun U ↦ U) (fun _ h ↦ h.1)
  change f =ᵐ[μ.restrict (⋃ U ∈ I, U)] 0
  rw [← he]
  exact (ae_restrict_biUnion_iff (fun U ↦ U) hc _).mpr fun U hU ↦ (hT hU).2.2

theorem ae_zero_off_essSupport [SecondCountableTopology X] :
    f =ᵐ[μ.restrict ((Ω : Set X) \ essSupport μ Ω f)] 0 := by
  have he : (Ω : Set X) \ essSupport μ Ω f = zeroRegion μ Ω f := by
    rw [essSupport, sdiff_sdiff_right_self, inter_eq_self_of_subset_right zeroRegion_subset]
  rw [he]
  exact ae_zero_zeroRegion

theorem essSupport_congr (h : f =ᵐ[μ.restrict Ω] g) :
    essSupport μ Ω f = essSupport μ Ω g := by
  have he : ∀ U : Set X, U ⊆ Ω → (f =ᵐ[μ.restrict U] 0 ↔ g =ᵐ[μ.restrict U] 0) := by
    intro U hU
    have hu : f =ᵐ[μ.restrict U] g :=
      h.filter_mono (ae_mono (Measure.restrict_mono hU le_rfl))
    exact ⟨hu.symm.trans, hu.trans⟩
  unfold essSupport zeroRegion
  have he' : {U : Set X | IsOpen U ∧ U ⊆ Ω ∧ f =ᵐ[μ.restrict U] 0} =
      {U : Set X | IsOpen U ∧ U ⊆ Ω ∧ g =ᵐ[μ.restrict U] 0} :=
    Set.ext fun U ↦ and_congr_right fun _ ↦ and_congr_right (he U)
  rw [he']

end Support

section Coordinates
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An exponent for each spatial coordinate. -/
abbrev MultiIndex (d : ℕ) := Fin d → ℕ

def monomial (α : MultiIndex d) (x : Domain d) : ℝ := ∏ j, x j ^ α j

def coordinateDirections (α : MultiIndex d) : List (Domain d) :=
  (List.finRange d).flatMap fun j ↦ List.replicate (α j) (EuclideanSpace.single j 1)

@[simp] theorem coordinateDirections_length (α : MultiIndex d) :
    (coordinateDirections α).length = ∑ j, α j := by
  simp only [coordinateDirections, List.length_flatMap, List.length_replicate]
  exact (List.sum_toFinset α (List.nodup_finRange d)).symm.trans (by simp)

@[simp] theorem coordinateDirections_zero (d : ℕ) :
    coordinateDirections (0 : MultiIndex d) = [] :=
  List.length_eq_zero_iff.mp (by simp)

/-- The multi-index weak derivative on the Euclidean domain. -/
def HasWeakPartial (Ω : Opens (Domain d)) (α : MultiIndex d) (f g : Domain d → E) : Prop :=
  HasWeakDeriv volume Ω (coordinateDirections α) f g

theorem HasWeakPartial.equation {Ω : Opens (Domain d)} {α : MultiIndex d} {f g : Domain d → E}
    (h : HasWeakPartial Ω α f g) (φ : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set (Domain d)), φ x • g x) =
      ((-1 : ℝ) ^ (∑ j, α j)) •
        ∫ x in (Ω : Set (Domain d)), testD (coordinateDirections α) φ x • f x := by
  rw [test_integral_eq, test_integral_eq]
  simpa only [coordinateDirections_length] using HasWeakDeriv.equation h φ

theorem weakPartial_zero_iff [CompleteSpace E] {Ω : Opens (Domain d)} {f g : Domain d → E} :
    HasWeakPartial Ω 0 f g ↔ LocallyIntegrableOn f Ω ∧ f =ᵐ[volume.restrict Ω] g := by
  rw [HasWeakPartial, coordinateDirections_zero, weakDeriv_nil_iff]

/-- Taking the ordinary pointwise function norm of the tuple would give the
maximum component. The `PiLp` type stores the square sum prescribed in §4. -/
abbrev Gradient (d : ℕ) (E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : Fin d ↦ E)

omit [NormedSpace ℝ E] in
theorem gradient_norm_sq (u : Gradient d E) : ‖u‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u

def HasWeakGradient (Ω : Opens (Domain d)) (f : Domain d → E)
    (g : Domain d → Gradient d E) : Prop :=
  LocallyIntegrableOn f Ω ∧
  ∀ j : Fin d, HasWeakDeriv volume Ω [EuclideanSpace.single j 1] f (fun x ↦ g x j)

theorem HasWeakGradient.unique [CompleteSpace E] {Ω : Opens (Domain d)}
    {f : Domain d → E} {g h : Domain d → Gradient d E}
    (hg : HasWeakGradient Ω f g) (hh : HasWeakGradient Ω f h) :
    g =ᵐ[volume.restrict Ω] h := by
  have ha := ae_all_iff.mpr (fun j ↦ (hg.2 j).unique (hh.2 j))
  filter_upwards [ha] with x hx using PiLp.ext fun i ↦ hx i

end Coordinates

end Curvature.Sobolev
