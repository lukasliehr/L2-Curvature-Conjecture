import Curvature.Registration.Prefix.Labels
import Curvature.Registration.NormalizedInput

/-!
# Ordered derivatives and the terminal atom budget

Definition `terminal:bounds`, part (2). The spatial word acts
rightmost first on mixed matrix entries. In the error the spatial
curl is applied after the whole word. The time suprema are taken
over all leaves of the actual terminal slab, including both caps.
-/

open Filter MeasureTheory Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal

open Registration (SignedWitness UnitSlab UnitCoefficient)
open Connection (Mat)
open Angular (Sphere σ)
open Registration.Prefix

local notation "A" => 𝓡∂ 4

abbrev Word (p : ℕ) := Fin p → Spatial

namespace Orders

variable (R : UnitSlab true) {p : ℕ}

def directions (w : Word p) : List (∀ x : R.M, TangentSpace A x) :=
  List.ofFn fun i => R.C.e (w i).succ

def ordered {ι : Type*} (p : ℕ) (F : ι → R.M → Mat) (a : Word p × ι) :=
  Connection.word A (directions R a.1) (F a.2)

theorem ordered_zero {ι : Type*} (F : ι → R.M → Mat) (w : Word 0) (i : ι) :
    ordered R 0 F (w,i) = F i := rfl

theorem ordered_succ {ι : Type*} (F : ι → R.M → Mat) (w : Word (p+1)) (i : ι) :
    ordered R (p+1) F (w,i) = R.d (ordered R p F) (w 0,Fin.tail w,i) := by
  rw [ordered,directions,List.ofFn_succ,Connection.word]
  rfl

def error (p : ℕ) (a : Word p × Spatial) (x : R.M) :=
  ordered R p R.C.spatialA a x -
    ∑ i, ∑ k, WeylArray.epsilon a.2 i k •
      R.d (ordered R p R.potential.B) (i,a.1,k) x

theorem error_zero (w : Word 0) (i : Spatial) : error R 0 (w,i) = R.E₀ i := rfl

def primary (p : ℕ) : ℝ≥0∞ :=
  ⨆ s : R.J, R.arraySize (ordered R p R.C.A) s 6 +
    R.arraySize (ordered R (p+1) R.C.A) s 2 +
    R.arraySize (ordered R p (R.dt R.C.spatialA)) s 2

def secondary (p : ℕ) : ℝ≥0∞ :=
  ⨆ s : R.J, R.arraySize (R.d (error R p)) s 3 + R.arraySize (R.dt (error R p)) s 3 +
    R.arraySize (ordered R (p+1) R.A₀) s 3 +
    R.arraySize (ordered R (p-1) (R.dt R.C.spatialA)) s 6

def entry (p : ℕ) (w : Word p) (k : Spatial) (u v : Slot) (x : R.M) :=
  ordered R p R.potential.B (w,k) x u v

end Orders

variable {M η : ℝ} (W : SignedWitness true M η)

/-- The labels are the two distinguished points and the two time
copies. The phase pair and the physical frame belong to W itself. -/
structure Spectra (W : SignedWitness true M η) where
  coeff : ∀ p : ℕ, Word p → Spatial → Slot → Slot → UnitCoefficient (Labels.sources W.phases)
  zero : ∀ p w k u v γ, (coeff p w k u v).f (γ,0) = 0
  represents : ∀ p w k u v, (coeff p w k u v).Represents (Orders.entry W.R p w k u v)

namespace Spectra

variable {W} (Z : Spectra W)

def cost (p : ℕ) := ∑ w, ∑ k, ∑ u, ∑ v, (Z.coeff p w k u v).c.budget

theorem mask (γ : Labels.Γ) (x : W.R.M) :
    W.R.τ x ∈ (Labels.sources W.phases).cut γ ↔ W.R.τ x ≤ -(Labels.time γ).val := by
  change W.R.τ x ∈ W.R.J.carrier ∩
    {r | 0 ≤ (-1:ℝ) * (r - (-1) * (Labels.time γ).val)} ↔ _
  rw [mem_inter_iff,and_iff_right (W.R.slab.values x)]
  simp

theorem field (p : ℕ) (w : Word p) (k : Spatial) (u v a : Slot)
    (γ : Labels.Γ) (θ : Sphere) (x : W.R.M) :
    let Q := Z.coeff p w k u v
    let phase := (W.phases (Labels.branch γ)).u θ
    Q.field a (γ,θ) x = if W.R.τ x ≤ -(Labels.time γ).val then
      Complex.I * Connection.D A (W.R.C.e a) phase x * Q.profile.fibre (γ,θ) (phase x)
      else 0 := by
  intro Q phase
  rw [Registration.UnitCoefficient.field]
  by_cases hx : W.R.τ x ≤ -(Labels.time γ).val
  · erw [if_pos hx,indicator_of_mem (show x ∈ W.R.τ ⁻¹' (Labels.sources W.phases).cut γ from
      (mask γ x).mpr hx)]
    rfl
  · erw [if_neg hx,indicator_of_notMem (show x ∉ W.R.τ ⁻¹' (Labels.sources W.phases).cut γ from
      fun hm => hx ((mask γ x).mp hm))]

/-- The product Bochner integral, with one coefficient and profile
for all four derivative directions on all compact restrictions. -/
theorem identity (p : ℕ) (w : Word p) (k : Spatial) (u v a : Slot)
    (D : Set W.R.M) (hD : IsCompact D) :
    let Q := Z.coeff p w k u v
    Integrable (Q.classes a D) (Labels.ν.prod σ) ∧
    Connection.D A (W.R.C.e a) (Orders.entry W.R p w k u v)
      =ᵐ[W.R.dV.restrict D] ⇑(Complex.reCLM.compLpL 2 (W.R.dV.restrict D)
        (∫ x, Q.classes a D x ∂Labels.ν.prod σ)) := by
  intro Q
  have hh := Z.represents p w k u v
  have hi : Integrable (Q.classes a D) (Labels.ν.prod σ) := hh.integrable a D hD
  refine ⟨hi,?_⟩
  have he := hh.identity a D hD
  rw [Registration.UnitCoefficient.realPart,(MaskBackground.bochner (hh.integrable a D hD)).2.2] at he
  exact he

end Spectra
end Curvature.Terminal
