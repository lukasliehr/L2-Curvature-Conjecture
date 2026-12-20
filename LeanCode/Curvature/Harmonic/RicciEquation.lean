import Curvature.Harmonic.Condition

/-!
# The Ricci equation with vanishing harmonic gauge

`st:x3-019:harmonic-ricci`. The open-set equality of the gauge to zero
makes its ordinary derivatives vanish, before applying the coordinate identity.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.RicciCoordinates

variable {g : X 3 → Mat 3} {Ω : Set (X 3)} {x : X 3}

theorem harmonic_ricci (hΩ : IsOpen Ω) (h : ContDiffOn ℝ 2 g Ω)
    (hp : ∀ y ∈ Ω, (g y).PosDef) (hc : ∀ y ∈ Ω, ∀ j, gauge g j y = 0)
    (hx : x ∈ Ω) (i j : Fin 3) :
    (∑ a, ∑ b, (g x)⁻¹ a b * hess g x a b i j) =
      -2 * ricci g x i j + 2 * Q (g x)⁻¹ (grad g x) i j := by
  have hm : Metric₂ g Ω := ⟨hΩ,h,
    fun y hy => Matrix.isHermitian_iff_isSymm.mp (hp y hy).isHermitian,
    fun y hy => (hp y hy).det_pos.ne'⟩
  have hz (a b : Fin 3) : part a (gauge g b) x = 0 := by
    have he : gauge g b =ᶠ[𝓝 x] fun _ => 0 :=
      eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y hy => hc y hy b
    rw [part, he.fderiv_eq, fderiv_fun_const]
    rfl
  rw [hm.ricci_formula hx, hz, hz]
  ring

theorem classical_harmonic_iff (hΩ : IsOpen Ω) (h : ContDiffOn ℝ 2 g Ω)
    (hp : ∀ y ∈ Ω, (g y).PosDef) :
    (∀ y ∈ Ω, (∀ k : Fin 3, laplace g (fun z => z k) y = 0) ∧ ricci g y = 0) ↔
    (∀ y ∈ Ω, (∀ j, gauge g j y = 0) ∧
      ∀ i j, (∑ a, ∑ b, (g y)⁻¹ a b * hess g y a b i j) =
        2 * Q (g y)⁻¹ (grad g y) i j) := by
  have hm : Metric₁ g Ω := ⟨hΩ,h.of_le (by norm_num),hp⟩
  constructor
  · intro hh y hy
    have hc := fun z hz => (hm.harmonic_iff hz).mp (hh z hz).1
    refine ⟨hc y hy,fun i j => ?_⟩
    rw [harmonic_ricci hΩ h hp hc hy,(hh y hy).2,Matrix.zero_apply, mul_zero, zero_add]
  · intro he y hy
    have hc := fun z hz => (he z hz).1
    refine ⟨(hm.harmonic_iff hy).mpr (hc y hy),?_⟩
    ext i j
    rw [Matrix.zero_apply]
    have h₁ := harmonic_ricci hΩ h hp hc hy i j
    rw [(he y hy).2 i j] at h₁
    linarith

end Curvature.RicciCoordinates
