import Curvature.Initial.EnergyMap.Base

/-!
# Exact derivative domain of the energy identification

Lemma `st:fd091-1:energy`. The unweighted velocity is tested for
a weak gradient, and the homogeneous position for every ordered
second partial. Both statements concern the original representatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.EnergyMap
open Angular (Space)
open Sobolev (L2Class axis Hs)
open Sobolev.Homogeneous (Gradients)
open FIO (Scalar G H₁)
open FIO.Homogeneous (Dot First absolute Partials Hessian)
open FIO.Spectral (Energy energy_norm)
open FIO.Weights (pair pair_sq pair_surj)
open Inversion (values derivatives)

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

open FIO.Homogeneous (component includeH1_value includeH1_weak)

def FiniteOrder (z : Energy) :=
  (∃ h, Hessian z.fst h) ∧ (∃ g, Partials z.snd g)

theorem scalar_iff (w : Scalar) :
    w ∈ range (Hs.physical (d := 3) (E := ℂ) zero_le_one) ↔ ∃ g, Partials w g :=
  (FIO.Homogeneous.integrable_iff_one w).symm.trans (FIO.Homogeneous.integrable_iff_partials w)

theorem velocity_iff (w : Scalar) :
    (∃ g, Partials w g) ↔ ∃ v : Dot, ⇑v.value =ᵐ[volume] ⇑w := by
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := (scalar_iff w).mpr h
    exact ⟨_,includeH1_value v⟩
  rintro ⟨v,hv⟩
  exact ⟨_,FIO.Homogeneous.weak_of_value hv⟩

theorem finite_iff (z : Energy) : FiniteOrder z ↔
    (∃ h, Hessian z.fst h) ∧ ∃ v : Dot, ⇑v.value =ᵐ[volume] ⇑z.snd :=
  and_congr_right' (velocity_iff z.snd)

theorem domain (z : Energy) : J₁ z ∈ range values ↔ FiniteOrder z := by
  rw [FiniteOrder,← FIO.Homogeneous.second_iff,← scalar_iff]
  constructor
  · rintro ⟨y,hy⟩
    have h₀ : Hs.physical zero_le_one (y 0) = absolute z.fst := congrArg (· 0) hy
    have h₁ : Hs.physical zero_le_one (y 1) = Complex.I • z.snd := congrArg (· 1) hy
    exact ⟨⟨y 0,h₀⟩,⟨(-Complex.I) • y 1,by rw [map_smul,h₁,i_left]⟩⟩
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  refine ⟨WithLp.toLp 2 ![u,Complex.I • v],PiLp.ext fun i => ?_⟩
  fin_cases i
  · exact hu
  change Hs.physical zero_le_one (Complex.I • v) = Complex.I • z.snd
  rw [map_smul,hv]

theorem partial_unique {f : Scalar} {g h : Fin 3 → Scalar} (hg : Partials f g) (hh : Partials f h) :
    g = h := by
  funext j
  apply Lp.ext
  simpa using (hg j).unique (hh j)

theorem derivative_formula {z : Energy} {y : H₁} (hy : values y = J₁ z)
    {h : Fin 3 → Fin 3 → Scalar} {g : Fin 3 → Scalar} (hh : Hessian z.fst h)
    (hg : Partials z.snd g) :
    ‖derivatives y 0‖^2 = (∑ j, ∑ k, ‖h j k‖^2) ∧
    ‖derivatives y 1‖^2 = ∑ j, ‖g j‖^2 := by
  have h₀ : Hs.physical zero_le_one (y 0) = absolute z.fst := congrArg (· 0) hy
  have h₁ : Hs.physical zero_le_one ((-Complex.I) • y 1) = z.snd := by
    have he : Hs.physical zero_le_one (y 1) = Complex.I • z.snd := congrArg (· 1) hy
    rw [map_smul,he,i_left]
  have hw (i : Fin 2) : ‖derivatives y i‖^2 =
      ∑ j, ‖component j (Inversion.Classes.energy (y i))‖^2 := FIO.Homogeneous.norm_sq _
  constructor
  · have hh₀ : Partials (absolute z.fst) (fun j => component j (Inversion.Classes.energy (y 0))) := by
      rw [← h₀]
      exact includeH1_weak _
    exact (hw 0).trans (FIO.Homogeneous.second_norm hh₀ hh)
  have hh₁ : Partials z.snd
      (fun j => component j (Inversion.Classes.energy ((-Complex.I) • y 1))) := by
    rw [← h₁]
    exact includeH1_weak _
  rw [hw,partial_unique hg hh₁]
  simp only [map_smul,norm_smul,norm_neg,Complex.norm_I,one_mul]

theorem derivatives_sq {z : Energy} {y : H₁} (hy : values y = J₁ z)
    {h : Fin 3 → Fin 3 → Scalar} {g : Fin 3 → Scalar} (hh : Hessian z.fst h)
    (hg : Partials z.snd g) :
    ‖derivatives y‖^2 = (∑ j, ∑ k, ‖h j k‖^2) + ∑ j, ‖g j‖^2 := by
  obtain ⟨h₁,h₂⟩ := derivative_formula hy hh hg
  rw [FIO.pair_norm,h₁,h₂]

end Curvature.Initial.EnergyMap
