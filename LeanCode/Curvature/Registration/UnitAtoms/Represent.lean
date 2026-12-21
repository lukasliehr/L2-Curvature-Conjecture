import Curvature.Registration.UnitAtoms.Family

/-!
# Closed masks and representation on the unit slab

Compact restrictions see the same differentiated classes after
erasing cut endpoints. This permits one joint radial representative
to verify the identities for all four directions. The labels,
angular choices and budgets do not change.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration

open Angular (Sphere σ)
local notation "A" => 𝓡∂ 4
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)
variable {terminal : Bool} {R : UnitSlab terminal}
    {n : ℕ} {ph : Fin n → UnitPhase R} {G : UnitSources ph}
    {C₀ : ℝ} (hc : 1 ≤ C₀)
    (hb : ∀ i θ p, (ph i).b θ p ∈ Icc C₀⁻¹ C₀)

namespace UnitCoefficient
variable (Q : UnitCoefficient G)

theorem ae_field (i : Slot) (z : G.Γ × Sphere) :
    (G.family hc hb).field i Q.profile z =ᵐ[R.dV] Q.field i z := by
  let I := G.cut z.1
  let Z := R.τ ⁻¹' I
  let W := R.τ ⁻¹' interior I
  have hw : MeasurableSet W := isOpen_interior.measurableSet.preimage
    R.slab.clock_smooth.continuous.measurable
  have hm : R.dV.restrict Z = R.dV.restrict W :=
    (G.phase z.1).volume_ends z.2 (G.cut_ord z.1)
  have he : ∀ᵐ p ∂R.dV, p ∈ Z → p ∈ W := by
    refine (ae_restrict_iff' ((G.cut_ord z.1).measurableSet.preimage
      R.slab.clock_smooth.continuous.measurable)).mp ?_
    rw [hm]
    exact ae_restrict_mem hw
  filter_upwards [he] with p hp
  by_cases h : p ∈ Z
  · rw [Cartan.PhaseFamily.field,Cartan.PhaseFamily.atom_eq _ _ _ _ _ (hp h),
      field,indicator_of_mem h]
    rfl
  · have hh : R.τ p ∉ interior ((G.family hc hb).cut z.1) :=
      fun h' => h (show R.τ p ∈ G.cut z.1 from interior_subset h')
    rw [Cartan.PhaseFamily.field,Cartan.PhaseFamily.atom_zero _ _ _ _ _ hh,
      field,indicator_of_notMem h]

theorem ae_classes {φ : R.M → ℝ} (h : Q.Represents φ) (i : Slot) (K : Set R.M) (hk : IsCompact K) :
    (G.family hc hb).classes b₄ i Q.profile K =ᵐ[G.ν.prod σ] Q.classes i K := by
  filter_upwards [(G.family hc hb).ae_field b₄ i Q.profile hk,h.local_mem i K hk] with z hz hz'
  have he : ⇑(Q.classes i K z) =ᵐ[R.dV.restrict K] Q.field i z :=
    Fourier.ProductL2.coe_slice (f := Function.uncurry (Q.field i)) (x := z) hz'
  exact Lp.ext ((hz.2.trans (ae_restrict_of_ae (Q.ae_field hc hb i z))).trans he.symm)

theorem represented {φ : R.M → ℝ} (h : Q.Represents φ) :
    (G.family hc hb).Represents b₄ Q.c R.J.carrier φ := by
  let P := G.family hc hb
  refine P.represents_of_joint b₄ Q.c Q.profile h.smooth R.J.connected Subset.rfl Subset.rfl ?_
  intro K hK i
  have he : P.synthesis b₄ Q.c Q.profile K i = Q.realPart i K := by
    rw [Cartan.PhaseFamily.synthesis,realPart,(P.iterated b₄ i Q.profile hK).2.2,
      (MaskBackground.bochner (h.integrable i K hK)).2.2,
      integral_congr_ae (Q.ae_classes hc hb h i K hK)]
    rfl
  rw [he]
  refine (h.identity i K hK).symm.trans (.of_forall fun p => ?_)
  exact (indicator_of_mem (show p ∈ R.τ ⁻¹' R.J.carrier from R.slab.values p) _).symm

end UnitCoefficient

include hc hb in
theorem unit_atoms {ι : Type*} [Fintype ι] {H : ℝ}
    (φ : ι → R.M → ℝ) (Q : ι → UnitCoefficient G)
    (hr : ∀ i, (Q i).Represents (φ i))
    (hH : (∑ i, (Q i).c.budget) ≤ ENNReal.ofReal H) :
    ∃ P : Cartan.PhaseFamily R.cartan C₀ G.ν, G.Retains P ∧
      (∀ i, P.Represents b₄ (Q i).c R.J.carrier (φ i)) ∧
      (∑ i, (Q i).c.budget) ≤ ENNReal.ofReal H :=
  ⟨G.family hc hb,G.retains hc hb,fun i => (Q i).represented hc hb (hr i),hH⟩

end Curvature.Registration
