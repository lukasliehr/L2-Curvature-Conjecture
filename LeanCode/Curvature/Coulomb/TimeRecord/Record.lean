import Curvature.Coulomb.TimeRecord.Regularity
import Curvature.Coulomb.TimeRecord.Wave
import Curvature.Strategy.Restrict.Small

/-!
# The temporal and potential fields of the window record

Lemma `st:fd198-1:time-record`. The slab `[0,a] × ℝ³` of a maximal vacuum development with a smooth
adapted Coulomb frame is read in the labels F of its initial normal product. The hypotheses are the
paths of g, E and the spatial connection of all orders, one time derivative of `g⁻¹, n, n⁻¹` and of
`(a_i)`, and the paths of the temporal matrices. Then the slice-normalized potential of (N4) exists,
is unique, is smooth up to both caps and restricts to every set of times, and the six paths of field
(2) of the window regularity are continuous on `[0,a]` for every `a > 0`. The entries `V k` of the
potential satisfy `V k, T(V k) ∈ L⁶(dx)` and `D_x(V k), D_x(T(V k)) ∈ L²(dx)` at every time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Coulomb.Window (LpPath)
open Harmonic (X)
open LowReference (arrayField spaceGradient spaceGradient_congr)
open Optical.Lapse (slab)
open Optical.Lapse.Labels (D_push framed)
open Sobolev (classicalGradient)
open Strategy (Pair Slab)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u
variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)

/-- Field (2) of `st:fm180-3:window-regularity` in the labels F of a normal product, over the
interval of S of any positive length. For `F(t,x) = X(t,Ψ x)` it is `TemporalRecord S Ψ V`. -/
structure LabelRecord (V : Fin 3 × Pair → S.M → ℝ) : Prop where
  potential : S.SmoothPotential V
  temporal : ArrayMeet S.τ {4,⊤} (framed P S.setting).pairs₀
  gradient : ArrayMeet S.τ {2,3} ((framed P S.setting).d (framed P S.setting).pairs₀)
  second : ArrayPath S.τ (3/2)
    ((framed P S.setting).d ((framed P S.setting).d (framed P S.setting).pairs₀))
  time : ArrayPath S.τ (42/13) ((framed P S.setting).dt (framed P S.setting).pairs₀)
  time_gradient : ArrayPath S.τ (14/9)
    ((framed P S.setting).d ((framed P S.setting).dt (framed P S.setting).pairs₀))
  wave : LpPath (Icc 0 S.τ) 2 volume fun t (x : X) =>
    spaceGradient (arrayField fun k z => S.setting.box (V k) (F z)) (t,x)

theorem label_record_iff (Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) (V : Fin 3 × Pair → S.M → ℝ) :
    TemporalRecord S Ψ V ↔ LabelRecord S (S.coords_product Ψ) V :=
  ⟨fun h => ⟨h.potential,h.temporal,h.gradient,h.second,h.time,h.time_gradient,h.wave⟩,
    fun h => ⟨h.potential,h.temporal,h.gradient,h.second,h.time,h.time_gradient,h.wave⟩⟩

/-- The scalar v on the leaf at time t belongs to the energy class: `v ∈ L⁶(dx)` and
`D_x v ∈ L²(dx)` in the labels F. -/
def LeafEnergy (F : ℝ × X → S.M) (t : ℝ) (v : S.M → ℝ) : Prop :=
  MemLp (fun x : X => v (F (t,x))) 6 volume ∧
    MemLp (classicalGradient fun x : X => v (F (t,x))) 2 volume

/-- The conclusion of `st:fd198-1:time-record` for the potential V: the record, uniqueness, the
energy classes of `V k` and `T(V k)` on every leaf, and the restriction to every set of times and to
every prefix. -/
structure TimeConclusion (V : Fin 3 × Pair → S.M → ℝ) : Prop where
  record : LabelRecord S P V
  unique : ∀ W, S.SmoothPotential W → W = V
  energy : ∀ t ∈ Icc 0 S.τ, ∀ k, LeafEnergy S F t (V k) ∧ LeafEnergy S F t (S.setting.T (V k))
  subinterval : ∀ I : Set ℝ, S.IsPotential I V ∧ ∀ W, S.IsPotential I W → ∀ s : S.J, s.val ∈ I →
    ∀ k, (fun z : S.Leaf s => W k z.val) =ᵐ[S.μ s] fun z => V k z.val
  restrict : ∀ (s : ℝ) (h₀ : 0 < s) (hs : s ≤ S.τ),
    (S.restrict h₀ hs).SmoothPotential fun k => V k ∘ S.inc h₀ hs

variable {S} {Λ ν : ℝ}

/-- **Lemma** `st:fd198-1:time-record`. -/
theorem time_record (hc : S.setting.Coulomb) (h : TimeInput (framed P S.setting) Λ ν) :
    ∃ V : Fin 3 × Pair → S.M → ℝ, TimeConclusion S P V := by
  obtain ⟨V,u,hV,hu,hF⟩ := exists_label_potential S P h
  have ha : 0 < S.τ := S.positive
  have hm := Optical.Lapse.Labels.maximal (P := P) (C := S.setting)
  have hv := Optical.Lapse.Labels.vacuum (P := P) (C := S.setting) S.maximal.vacuum
  have hc' := Optical.Lapse.Labels.coulomb (P := P) (C := S.setting) hc
  obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := temporal_paths hm hv hc' h
  have hw : LpPath (Icc 0 S.τ) 2 volume fun t (x : X) =>
      spaceGradient (arrayField fun k z => S.setting.box (V k) (F z)) (t,x) := by
    refine lpPath_congr (tame_gradient ha fun k => wave_tame h hm hv hc' (hu k)) fun t ht =>
      funext fun x => spaceGradient_congr (fun z hz => ?_) ⟨ht,mem_univ _⟩
    exact congrArg (WithLp.toLp 2) (funext fun k =>
      (box_label S P (hV.smooth k) (fun y hy => (hF k y hy).symm) hz).symm)
  refine ⟨V,⟨hV,p₁,p₂,p₃,p₄,p₅,hw⟩,fun W hW => hW.unique hV,fun t ht k => ?_,
    fun I => ⟨fun s _ => hV.potential s s.property,fun W hW s hs k =>
      (hV.potential s s.property k).ae_eq (hW s hs k)⟩,fun s h₀ hs =>
        ⟨(hV.potential.restrict h₀ hs).mono (Icc_subset_Icc_right hs),
          fun k => Slab.scalar_inc h₀ hs (hV.smooth k)⟩⟩
  have h₁ : (fun x : X => V k (F (t,x))) = fun x => u k (t,x) :=
    funext fun x => hF k _ ⟨ht,mem_univ _⟩
  have h₂ : (fun x : X => S.setting.T (V k) (F (t,x))) = fun x => fderivWithin ℝ (u k) (slab S.τ)
      (t,x) ((framed P S.setting).e 0 (t,x)) :=
    funext fun x => (D_push (hV.smooth k) (fun y hy => (hF k y hy).symm) ⟨ht,mem_univ _⟩ 0).symm
  rw [LeafEnergy,LeafEnergy,h₁,h₂]
  exact normal_energy h hm hv hc' (hu k) ht

end Curvature.Coulomb.TimeRecord
