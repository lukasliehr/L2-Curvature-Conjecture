import Curvature.Parabolic.Composition.Param

/-!
# Uniform smallness of coefficient differences

Use compactness on the core times the closed jet ball, then
the exact exterior identity. Apply the argument to all coordinate
derivatives of the required finite order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff SchwartzMap
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Domain axis directional coordinateDirections MultiIndex)

open Sobolev (Hs)
open Sobolev.Product (size H4 four_gt uniform)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {G : Domain d → X × Z → ℝ} {P : Set (Domain d)}
    {y₀ y₁ : X} {r : ℝ} {μ : Domain d}

namespace Param
variable (h : Param G P y₀ y₁ r) {ν : Domain d}

include h
theorem nearby (hμ : μ ∈ P) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν in 𝓝 μ, ∀ y z, ‖z‖ ≤ ρ → ‖G ν (y,z) - G μ (y,z)‖ ≤ ε := by
  let D := P ×ˢ (univ : Set (X × Z))
  let K := core y₀ y₁ r ×ˢ closedBall (0:Z) ρ
  have hc : IsCompact K := (core_compact ..).prod (isCompact_closedBall ..)
  have ht : ContinuousOn (fun p : Domain d × (X × Z) => ‖G p.1 p.2 - G μ p.2‖) D :=
    (h.smooth.continuousOn.sub ((h.static hμ).smooth.continuous.comp continuous_snd).continuousOn).norm
  have ho := ht.isOpen_inter_preimage (h.isOpen.prod isOpen_univ) (isOpen_Iio (a := ε))
  have hs : ({μ} : Set (Domain d)) ×ˢ K ⊆
      D ∩ {p | ‖G p.1 p.2 - G μ p.2‖ < ε} := by
    rintro ⟨_,x⟩ ⟨rfl,_⟩
    exact ⟨⟨hμ,trivial⟩,by simp [hε]⟩
  obtain ⟨U,V,hU,_,hm,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton hc ho hs
  filter_upwards [h.isOpen.eventually_mem hμ,hU.mem_nhds (hm rfl)] with ν hν hu
  intro y z hz
  have he : Exterior (G ν - G μ) y₀ y₁ r := fun x hx q =>
    congrArg₂ (· - ·) (h.exterior ν hν x hx q) (h.exterior μ hμ x hx q)
  obtain ⟨x,hx,he'⟩ := he.reduce y
  have hk : (x,z) ∈ K := ⟨hx,mem_closedBall_zero_iff.mpr hz⟩
  have hh : ‖G ν (x,z) - G μ (x,z)‖ < ε := (hsub (a := (ν,x,z)) ⟨hu,hv hk⟩).2
  exact (congrArg norm (he' z)).trans_le hh.le

theorem nearby_bound (hμ : μ ∈ P) (n : ℕ) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν in 𝓝 μ, Bound (G ν - G μ) n ρ ε := by
  induction n generalizing G with
  | zero =>
    filter_upwards [h.nearby hμ ρ hε] with ν hh
    intro l hl
    have hl' : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact hh
  | succ n ih =>
    have hu (i : Slot) : ∀ᶠ ν in 𝓝 μ,
        Bound (der i (G ν) - der i (G μ)) n ρ ε := ih (h.jet i)
    filter_upwards [h.isOpen.eventually_mem hμ,h.nearby hμ ρ hε,eventually_all.mpr hu]
      with ν hν hh ha
    intro l hl
    induction l using List.reverseRecOn with
    | nil => exact hh
    | append_singleton l i _ =>
      have he : der i (G ν - G μ) = der i (G ν) - der i (G μ) := by
        funext x
        rw [der,fderiv_sub ((h.static hν).smooth.differentiable (by simp) _)
          ((h.static hμ).smooth.differentiable (by simp) _)]
        rfl
      rw [append_der,he]
      exact ha i l (by simpa using hl)

theorem sub_static (hν : ν ∈ P) (hμ : μ ∈ P) :
    Static (G ν - G μ) y₀ y₁ r :=
  ⟨(h.static hν).smooth.sub (h.static hμ).smooth,
    fun x hx z => congrArg₂ (· - ·) (h.exterior ν hν x hx z) (h.exterior μ hμ x hx z),
    h.radius,h.outside⟩

theorem sub_value (hν : ν ∈ P) (hμ : μ ∈ P) (q : H4 Z) :
    (h.sub_static hν hμ).value q = (h.static hν).value q - (h.static hμ).value q := by
  apply Composition.ext
  intro x
  rw [← eval_apply,← eval_apply,map_sub,eval_apply,eval_apply,eval_apply,Static.value_apply,
    Static.value_apply,Static.value_apply,Pi.sub_apply,Pi.sub_apply]
  ring

end Param
end Curvature.Parabolic.Composition
