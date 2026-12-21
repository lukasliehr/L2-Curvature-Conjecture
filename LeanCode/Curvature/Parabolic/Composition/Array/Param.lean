import Curvature.Parabolic.Composition.Array.Fixed
import Curvature.Parabolic.Composition.Param
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Vector substitution in finite-dimensional parameter families

The parameter may be a product, for instance a translation label
and time. A linear change acts only on this parameter and leaves
the spatial and jet seminorms unchanged.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Hs Domain)
open Sobolev.Product (H4 four_gt)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

structure VectorParam (G : D → X × Z → EuclideanSpace ℝ ι) (P : Set D)
    (y₀ y₁ : X) (r : ℝ) : Prop where
  isOpen : IsOpen P
  smooth : ContDiffOn ℝ ∞ (Function.uncurry G) (P ×ˢ univ)
  exterior : ∀ μ ∈ P, Exterior (G μ) y₀ y₁ r
  radius : 0 < r
  outside : r < ‖y₁-y₀‖

namespace VectorParam

variable {G : D → X × Z → EuclideanSpace ℝ ι} {P : Set D} {y₀ y₁ : X} {r : ℝ}
    (h : VectorParam G P y₀ y₁ r) {μ : D} {q p : H4 Z} {ρ R : ℝ} {d : ℕ}

include h

theorem static (hμ : μ ∈ P) : VectorStatic (G μ) y₀ y₁ r :=
  ⟨contDiffOn_univ.mp (h.smooth.comp (f := fun z => (μ,z))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ⟨hμ,trivial⟩)),
    h.exterior μ hμ,h.radius,h.outside⟩

open Classical in
def value (h : VectorParam G P y₀ y₁ r) (z : D × H4 Z) : H4 (EuclideanSpace ℝ ι) :=
  if hz : z.1 ∈ P then (h.static hz).value z.2 else 0

theorem value_eq {z : D × H4 Z} (hz : z.1 ∈ P) :
    h.value z = (h.static hz).value z.2 := dif_pos hz

theorem value_apply {z : D × H4 Z} (hz : z.1 ∈ P) (x : X) :
    rep (h.value z) x = G z.1 (x,rep z.2 x) - G z.1 (y₁,0) := by
  rw [h.value_eq hz,VectorStatic.value_apply]

theorem estimate (hμ : μ ∈ P) (hρ : 0 < ρ) (hR : 0 < R)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ) (hqR : ‖q‖ ≤ R) :
    ‖h.value (μ,q)‖ ≤ arrayConstant ι * (Γ (G μ) 5 ρ).toReal * (1+r) * (1+R)^4 := by
  rw [h.value_eq hμ]
  exact (h.static hμ).estimate hρ hR hqρ hqR

theorem difference (hμ : μ ∈ P) (hρ : 0 < ρ) (hR : 0 < R)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ) (hqR : ‖q‖ ≤ R)
    (hpρ : ∀ x, ‖rep p x‖ ≤ ρ) (hpR : ‖p‖ ≤ R) :
    ‖h.value (μ,q) - h.value (μ,p)‖ ≤
      arrayConstant ι * (Γ (G μ) 5 ρ).toReal * (1+r) * (1+R)^4 * ‖q-p‖ := by
  rw [h.value_eq hμ,h.value_eq hμ]
  exact (h.static hμ).difference hρ hR hqρ hqR hpρ hpR

theorem coordinate (e : D ≃L[ℝ] Domain d) (i : ι) :
    Param (fun ν => EuclideanSpace.proj i ∘ G (e.symm ν)) (e.symm ⁻¹' P) y₀ y₁ r := by
  refine ⟨h.isOpen.preimage e.symm.continuous,?_,?_,h.radius,h.outside⟩
  · let f := fun z : Domain d × X × Z => (e.symm z.1,z.2)
    have hf : ContDiff ℝ ∞ f := (e.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hm : MapsTo f ((e.symm ⁻¹' P) ×ˢ univ) (P ×ˢ univ) := fun _ hz => ⟨hz.1,trivial⟩
    exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn (h.smooth.comp hf.contDiffOn hm)
  · exact fun ν hν y hy z => congrArg (EuclideanSpace.proj i) (h.exterior _ hν y hy z)

theorem value_assemble (e : D ≃L[ℝ] Domain d) {z : D × H4 Z} (hz : z.1 ∈ P) :
    h.value z = assemble 4 2 ι fun i => (h.coordinate e i).value (e z.1,z.2) := by
  apply Composition.ext
  intro x
  rw [h.value_apply hz]
  apply PiLp.ext
  intro i
  have he : (e z.1,z.2).1 ∈ e.symm ⁻¹' P := by simpa using hz
  rw [assemble_value four_gt,Param.value_apply _ he]
  simp only [Function.comp_apply,e.symm_apply_apply]
  rfl

theorem contDiff_of (e : D ≃L[ℝ] Domain d)
    (hc : ∀ i, ContDiffOn ℝ ∞ (h.coordinate e i).value ((e.symm ⁻¹' P) ×ˢ univ)) :
    ContDiffOn ℝ ∞ h.value (P ×ˢ univ) := by
  let f := fun z : D × H4 Z => (e z.1,z.2)
  have hf : ContDiff ℝ ∞ f := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo f (P ×ˢ univ) ((e.symm ⁻¹' P) ×ˢ univ) :=
    fun z hz => ⟨by simpa [f] using hz.1,trivial⟩
  have hv : ContDiffOn ℝ ∞ (fun z i => (h.coordinate e i).value (f z)) (P ×ˢ univ) :=
    contDiffOn_pi.mpr fun i => (hc i).comp hf.contDiffOn hm
  exact ((assemble 4 2 ι).contDiff.comp_contDiffOn hv).congr
    fun z hz => h.value_assemble e hz.1

end VectorParam
end Curvature.Parabolic.Composition
