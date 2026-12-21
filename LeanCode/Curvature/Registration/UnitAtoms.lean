import Curvature.Registration.UnitAtoms.Faces
import Curvature.Registration.UnitAtoms.Represent
import Curvature.Registration.UnitAtoms.Bounds

/-!
# Bochner representation on the unit slab

Lemma `st:fd188-1:unit-atoms`. Apply the bound for any finite list
to the given potential. Retain the nine boost entries and the actual
terminal normal labels. Neither the source space nor the coefficient
classes are altered when changing the numerical phase bound.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup ReferenceData)
open Angular (Sphere)
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)
variable {terminal : Bool} {R : UnitSlab terminal}
    {M η C₀ : ℝ} {ph : Fin 2 → UnitPhase R}
    (h : ∀ i, (ph i).Bounds M η) (G : UnitSources ph)

include h in
theorem unit_atoms_bound (hM : 1 ≤ M)
    (hc : Real.sqrt M ≤ C₀ ∨ C₀ = 2 ∧ 2*M*η ≤ 1/2)
    {ι : Type*} [Fintype ι] {H : ℝ}
    (φ : ι → R.M → ℝ) (Q : ι → UnitCoefficient G)
    (hr : ∀ i, (Q i).Represents (φ i))
    (hH : (∑ i, (Q i).c.budget) ≤ ENNReal.ofReal H) :
    ∃ P : Cartan.PhaseFamily R.cartan C₀ G.ν, G.Retains P ∧
      (∀ i, P.Represents b₄ (Q i).c R.J.carrier (φ i)) ∧
      (∑ i, (Q i).c.budget) ≤ ENNReal.ofReal H := by
  rcases hc with hc|⟨rfl,hm⟩
  · have hh := Real.sqrt_le_sqrt hM
    rw [Real.sqrt_one] at hh
    exact unit_atoms (hh.trans hc) (fun i => (h i).phase_bound hM hc) φ Q hr hH
  · exact unit_atoms (by norm_num : (1:ℝ) ≤ 2)
      (fun i θ p => ((h i).small hm θ p).1) φ Q hr hH

namespace SignedWitness

variable {c : Choices} {s : Setup c} {D : ReferenceData s}
    (W : SignedWitness terminal M η)

theorem boost_budget (hM : 1 ≤ M) (hη : η ∈ Ioc (0:ℝ) 1) :
    (∑ a, ∑ i : Spatial, (W.atoms.coeff a 0 i.succ).c.budget) ≤
      ENNReal.ofReal (2*M*η) := by
  refine le_trans ?_ (W.atoms.budget.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine Finset.sum_le_sum fun a _ => ?_
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Slot => ∑ i, (W.atoms.coeff a j i).c.budget)
      (fun _ _ => zero_le) (Finset.mem_univ 0)
    refine le_trans ?_ h
    rw [Fin.sum_univ_succ]
    exact le_add_left le_rfl
  · exact mul_le_mul_of_nonneg_right (by linarith) hη.1.le

def referenceSlab (hd : W.For D) (hM : 1 ≤ M) (hη : η ∈ Ioc (0:ℝ) 1) :
    ReferenceSlab D terminal (2*M) η := by
  have hc : Real.sqrt M ≤ Real.sqrt (2*M) := Real.sqrt_le_sqrt (by linarith)
  have hc' : 1 ≤ Real.sqrt (2*M) :=
    ((Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hM))).trans hc
  have hb (i : Fin 2) (θ : Sphere) (p : W.R.M) :
      (W.phases i).b θ p ∈ Icc (Real.sqrt (2*M))⁻¹ (Real.sqrt (2*M)) :=
    (W.bounds.phase i).phase_bound hM hc θ p
  exact
    { R := W.R
      cap := hd.cap
      n := 2
      phases := W.phases
      bounds := W.bounds.reference hM hη
      representation := fun a i =>
        { sources := W.sources
          family := W.sources.family hc' hb
          retains := W.sources.retains hc' hb
          coefficient := (W.atoms.coeff a 0 i.succ).c
          represents := (W.atoms.coeff a 0 i.succ).represented hc' hb
            (W.atoms.represents a 0 i.succ) }
      budget := W.boost_budget hM hη }

end SignedWitness
end Curvature.Registration
