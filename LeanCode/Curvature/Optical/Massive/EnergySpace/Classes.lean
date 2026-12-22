import Curvature.Optical.Massive.EnergySpace.Norm

/-!
# The finite-energy subspace of the joint L² classes

Use a seminorm on the submodule, so that no second instance
on the inherited L² type is needed. Separation is exact.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv)
open Heat.Parameter (Time)

variable {s C₀ h η : ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (D : Leaves C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)
    (R : (D.family hc).Bundle p q)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

def Intrinsic.zero : Intrinsic D hc R 0 where
  constraint := .of_forall fun _ => map_zero _
  dt := 0
  dx := 0
  mem := MemLp.zero
  time_mem := MemLp.zero
  space_mem := MemLp.zero
  weak_time := ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,fun _ => by simp⟩
  weak_space := by
    intro a Z
    have hw : part (0 : Base → Gradient 2 (Ambient p q)) a = 0 := rfl
    simp [hw]

def space : Submodule ℝ (Lp (Ambient p q) 2 (slab s)) where
  carrier := {u | ∃ v, Nonempty (Intrinsic D hc R v) ∧ ⇑u =ᵐ[slab s] v}
  zero_mem' := ⟨0,⟨Intrinsic.zero D hc R⟩,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro u w ⟨v,⟨d⟩,he⟩ ⟨v',⟨d'⟩,he'⟩
    exact ⟨v+v',⟨d.add d'⟩,(Lp.coeFn_add _ _).trans (he.add he')⟩
  smul_mem' := by
    rintro c u ⟨v,⟨d⟩,he⟩
    exact ⟨c • v,⟨d.smul c⟩,(Lp.coeFn_smul c _).trans (he.mono fun _ h => congrArg (c • ·) h)⟩

namespace space
variable {D hc R} (hR : constant (D.family hc) R) (u w : space D hc R)

def rep := u.property.choose

def lift : Intrinsic D hc R (rep u) := Classical.choice u.property.choose_spec.1

theorem ae : ⇑u.val =ᵐ[slab s] rep u := u.property.choose_spec.2

def size := (lift u).size

include hR

theorem eq {v : Base → Ambient p q} (d : Intrinsic D hc R v) (he : ⇑u.val =ᵐ[slab s] v) :
    size u = d.size := (lift u).congr hR d ((ae u).symm.trans he)

theorem finite : size u < ⊤ := (lift u).size_finite hR

theorem add : size (u+w) ≤ size u + size w := by
  refine (eq hR _ ((lift u).add (lift w)) ?_).trans_le ((lift u).size_add (lift w))
  exact (Lp.coeFn_add _ _).trans ((ae u).add (ae w))

theorem smul (c : ℝ) : size (c • u) = ‖c‖ₑ * size u := by
  refine (eq hR _ ((lift u).smul c) ?_).trans ((lift u).size_smul c)
  exact (Lp.coeFn_smul c _).trans ((ae u).mono fun _ hz => congrArg (c • ·) hz)

omit hR

def norm (hR : constant (D.family hc) R) : Seminorm ℝ (space D hc R) :=
  Seminorm.of (fun u => (size u).toReal)
    (fun u w => (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
      ⟨finite hR u,finite hR w⟩).ne (add hR u w)).trans_eq
        (ENNReal.toReal_add (finite hR u).ne (finite hR w).ne))
    (fun c u => by rw [smul hR u c,ENNReal.toReal_mul,toReal_enorm])

include hR

theorem norm_eq : ENNReal.ofReal (norm hR u) = size u := ENNReal.ofReal_toReal (finite hR u).ne

theorem norm_zero_iff : norm hR u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hh := norm_eq hR u
    rw [h,ENNReal.ofReal_zero] at hh
    exact Subtype.ext (Lp.ext (((ae u).trans ((lift u).separated hh.symm)).trans
      (Lp.coeFn_zero _ _ _).symm))
  rintro rfl
  exact map_zero _

end space
end Curvature.Optical.Massive.EnergySpace
