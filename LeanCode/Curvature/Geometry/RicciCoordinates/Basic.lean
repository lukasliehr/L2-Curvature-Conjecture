import Curvature.Geometry.RicciPolynomial
import Curvature.Geometry.Background.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coordinate derivatives of a twice differentiable metric

Definition 17.18, `st:fm019-1:coordinate-ricci`. The pointwise field can
have any signature. Matrix entries are read using the same ordered basis
as the differentiation slots.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.RicciCoordinates

abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

def axis (i : Fin d) : X d := EuclideanSpace.single i 1

def part {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin d) (f : X d → V) (x : X d) : V := fderiv ℝ f x (axis i)

def grad (g : X d → Mat d) (x : X d) : Jet d := fun i => part i g x

def hess (g : X d → Mat d) (x : X d) (i j : Fin d) : Mat d := part i (part j g) x

def Γ (g : X d → Mat d) (k i j : Fin d) (x : X d) : ℝ := G (g x)⁻¹ (grad g x) k i j

def gauge (g : X d → Mat d) (j : Fin d) (x : X d) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * (grad g x a b j - (1/2:ℝ) * grad g x j a b)

def ricci (g : X d → Mat d) (x : X d) : Mat d := Matrix.of fun i j =>
  (∑ k, part k (Γ g k i j) x) - (∑ k, part i (Γ g k k j) x) +
  (∑ k, ∑ a, Γ g k k a x * Γ g a i j x) - (∑ k, ∑ a, Γ g k i a x * Γ g a k j x)

structure Metric₂ (g : X d → Mat d) (Ω : Set (X d)) : Prop where
  isOpen : IsOpen Ω
  regular : ContDiffOn ℝ 2 g Ω
  symm : ∀ x ∈ Ω, (g x).IsSymm
  inv : ∀ x ∈ Ω, (g x).det ≠ 0

def coord (i j : Fin d) : Mat d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := A i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

variable {g : X d → Mat d} {Ω : Set (X d)} {x : X d}

theorem coord_regular {n : ℕ∞ω} (hg : ContDiffOn ℝ n g Ω) (i j : Fin d) :
    ContDiffOn ℝ n (fun y => g y i j) Ω :=
  (coord i j).contDiff.comp_contDiffOn hg

theorem part_coord (hg : DifferentiableAt ℝ g x) (p i j : Fin d) :
    part p (fun y => g y i j) x = part p g x i j := by
  change fderiv ℝ ((coord i j) ∘ g) x (axis p) = _
  rw [((coord i j).hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  rfl

theorem part_symm (ho : IsOpen Ω) (hg : DifferentiableAt ℝ g x)
    (hs : ∀ y ∈ Ω, (g y).IsSymm) (hx : x ∈ Ω) (p : Fin d) : (part p g x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have he : (fun y => g y j i) =ᶠ[𝓝 x] fun y => g y i j := by
    filter_upwards [ho.mem_nhds hx] with y hy using (hs y hy).apply i j
  rw [← part_coord hg, ← part_coord hg, part, part, he.fderiv_eq]

namespace Metric₂

variable (hg : Metric₂ g Ω)
include hg

theorem diff (hx : x ∈ Ω) : DifferentiableAt ℝ g x :=
  (hg.regular.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by norm_num)

theorem part_regular (i : Fin d) : ContDiffOn ℝ 1 (part i g) Ω :=
  (hg.regular.fderiv_of_isOpen hg.isOpen (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).clm_apply
    contDiffOn_const

theorem part_diff (hx : x ∈ Ω) (i : Fin d) : DifferentiableAt ℝ (part i g) x :=
  ((hg.part_regular i).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt one_ne_zero

theorem grad_symm (hx : x ∈ Ω) (i : Fin d) : (grad g x i).IsSymm :=
  part_symm hg.isOpen (hg.diff hx) hg.symm hx i

theorem hess_symm (hx : x ∈ Ω) (i j : Fin d) : (hess g x i j).IsSymm :=
  part_symm hg.isOpen (hg.part_diff hx j) (fun _ hy => hg.grad_symm hy j) hx i

theorem hess_comm (hx : x ∈ Ω) (i j : Fin d) : hess g x i j = hess g x j i := by
  have hr := hg.regular.contDiffAt (hg.isOpen.mem_nhds hx)
  obtain ⟨hi,hs⟩ := GeometryBackground.mixed_second hr (axis i) (axis j)
  exact (hi.trans hs).trans (GeometryBackground.mixed_second hr (axis j) (axis i)).1.symm

theorem inverse_regular : ContDiffOn ℝ 2 (fun y => (g y)⁻¹) Ω := by
  apply hg.isOpen.contDiffOn_iff.mpr
  intro y hy
  have hu := (g y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hg.inv y hy))
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ hu.unit).comp y (hg.regular.contDiffAt (hg.isOpen.mem_nhds hy))

theorem inverse_diff (hx : x ∈ Ω) : DifferentiableAt ℝ (fun y => (g y)⁻¹) x :=
  (hg.inverse_regular.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by norm_num)

theorem inverse_part (hx : x ∈ Ω) (i : Fin d) :
    part i (fun y => (g y)⁻¹) x = D (g x)⁻¹ (grad g x) i := by
  have hu := (g x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hg.inv x hx))
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp x (hg.diff hx).hasFDerivAt
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  change fderiv ℝ (Ring.inverse ∘ g) x (axis i) = _
  erw [h.fderiv, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  rw [show Ring.inverse (g x) = ↑(hu.unit⁻¹) from Ring.inverse_unit hu.unit]
  rfl

theorem Γ_regular (k i j : Fin d) : ContDiffOn ℝ 1 (Γ g k i j) Ω := by
  unfold Γ G
  refine contDiffOn_const.mul (ContDiffOn.sum fun l _ => ?_)
  exact ((coord_regular hg.inverse_regular k l).of_le (by norm_num)).mul
    (((coord_regular (hg.part_regular i) j l).add (coord_regular (hg.part_regular j) i l)).sub
      (coord_regular (hg.part_regular l) i j))

end Metric₂

end Curvature.RicciCoordinates
