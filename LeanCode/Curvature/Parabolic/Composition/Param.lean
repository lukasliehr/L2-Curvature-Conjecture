import Curvature.Parabolic.Composition.StaticBounds

/-!
# Smooth coefficient families with a fixed exterior

Lemma 20.9. All parameter and spatial-jet partials have the
same exterior identity and use the same domain of parameters.
The auxiliary total extension of substitution is only evaluated
on this open domain.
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

structure Param (G : Domain d → X × Z → ℝ) (P : Set (Domain d)) (y₀ y₁ : X) (r : ℝ) : Prop where
  isOpen : IsOpen P
  smooth : ContDiffOn ℝ ∞ (Function.uncurry G) (P ×ˢ univ)
  exterior : ∀ μ ∈ P, Exterior (G μ) y₀ y₁ r
  radius : 0 < r
  outside : r < ‖y₁-y₀‖

def dparam (i : Fin d) (G : Domain d → X × Z → ℝ) (μ : Domain d) (x : X × Z) :=
  fderiv ℝ (fun ν => G ν x) μ (axis i)

namespace Param
variable (h : Param G P y₀ y₁ r)

include h
theorem static (hμ : μ ∈ P) : Static (G μ) y₀ y₁ r :=
  ⟨contDiffOn_univ.mp (h.smooth.comp (f := fun z => (μ,z))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ⟨hμ,trivial⟩)),
    h.exterior μ hμ,h.radius,h.outside⟩

theorem at_point (hμ : μ ∈ P) (x : X × Z) :
    ContDiffAt ℝ ∞ (Function.uncurry G) (μ,x) :=
  h.smooth.contDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds ⟨hμ,trivial⟩)

theorem dparam_eq (hμ : μ ∈ P) (x : X × Z) (i : Fin d) :
    dparam i G μ x = fderiv ℝ (Function.uncurry G) (μ,x) (axis i,0) :=
  DFunLike.congr_fun (((h.at_point hμ x).differentiableAt (by simp)).hasFDerivAt.comp μ
    ((hasFDerivAt_id μ).prodMk (hasFDerivAt_const (𝕜 := ℝ) x μ))).fderiv _

theorem der_eq (hμ : μ ∈ P) (x : X × Z) (i : Slot) :
    der i (G μ) x = fderiv ℝ (Function.uncurry G) (μ,x) (0,dir i) :=
  DFunLike.congr_fun (((h.at_point hμ x).differentiableAt (by simp)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) μ x).prodMk (hasFDerivAt_id x))).fderiv _

theorem param (i : Fin d) : Param (dparam i G) P y₀ y₁ r := by
  refine ⟨h.isOpen,?_,?_,h.radius,h.outside⟩
  · exact ((h.smooth.fderiv_of_isOpen (h.isOpen.prod isOpen_univ)
      (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
      (contDiffOn_const (c := (axis i,(0:X × Z))))).congr (fun z hz => h.dparam_eq hz.1 _ _)
  · intro μ hμ y hy z
    have hh : (fun ν => G ν (y,z)) =ᶠ[𝓝 μ] fun ν => G ν (y₁,z) :=
      (h.isOpen.eventually_mem hμ).mono fun ν hν => h.exterior ν hν y hy z
    exact DFunLike.congr_fun (hh.fderiv_eq (𝕜 := ℝ)) _

theorem jet (i : Slot) : Param (fun μ => der i (G μ)) P y₀ y₁ r := by
  refine ⟨h.isOpen,?_,fun μ hμ => (h.exterior μ hμ).deriv (h.static hμ).smooth h.outside i,
    h.radius,h.outside⟩
  exact ((h.smooth.fderiv_of_isOpen (h.isOpen.prod isOpen_univ)
    (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
    (contDiffOn_const (c := ((0:Domain d),dir i)))).congr (fun z hz => h.der_eq hz.1 _ _)

open Classical in
def value (h : Param G P y₀ y₁ r) (z : Domain d × H4 Z) : H4 ℝ :=
  if hz : z.1 ∈ P then (h.static hz).value z.2 else 0

theorem value_eq {z : Domain d × H4 Z} (hz : z.1 ∈ P) :
    h.value z = (h.static hz).value z.2 := dif_pos hz

theorem value_apply {z : Domain d × H4 Z} (hz : z.1 ∈ P) (x : X) :
    rep (h.value z) x = G z.1 (x,rep z.2 x) - G z.1 (y₁,0) := by
  rw [h.value_eq hz,Static.value_apply]

end Param
end Curvature.Parabolic.Composition
