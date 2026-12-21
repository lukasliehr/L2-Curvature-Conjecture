import Curvature.Einstein.CanonicalSlab.Constraints.Slice

/-!
# Geometry of the unit time row

In `st:einstein-b:harmonic-data`, only the time-zero values need
the signature hypothesis. A given time orientation is tested by
pairing with a future reference vector. The interval can have
either endpoint at zero and the spatial open set can be empty.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein
open Sobolev (axis)
open CanonicalData (patch sliceIn pairing normal secondForm derivativeNormal g₀ g₁)
open CanonicalSlab (metric_pair)

structure HarmonicData (J : Time.Domain) (U : Set SpatialVector) (g : X → Sym 4) : Prop where
  openSet : IsOpen U
  zero : (0 : ℝ) ∈ J.carrier
  smooth : ContDiffOn ℝ 1 g (patch J U)
  frame : ∀ x ∈ U, ∃ b : Basis (Fin 4) ℝ X,
    Observer.LorentzFrame (metric g (point 0 x)).toBilinForm b 0
  time : ∀ x ∈ U, (g (point 0 x)).val 0 0 = -1
  mixed : ∀ x ∈ U, ∀ i : Fin 3, (g (point 0 x)).val 0 i.succ = 0

namespace HarmonicData

def first (g : X → Sym 4) (x : SpatialVector) : Mat 3 :=
  spatial (g (point 0 x)).val

variable {J : Time.Domain} {U : Set SpatialVector} {g : X → Sym 4}
    (P : HarmonicData J U g) {x : SpatialVector}

include P

theorem block_eq (hx : x ∈ U) :
    (g (point 0 x)).val = block (-1) 0 0 (first g x) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact P.time x hx
  · exact P.mixed x hx _
  · rw [(symm _).apply]
    exact P.mixed x hx _
  · rfl

theorem unit (hx : x ∈ U) : metric g (point 0 x) (axis 0) (axis 0) = -1 := by
  rw [metric_axis,P.time x hx]

theorem orthogonal (hx : x ∈ U) (v : SpatialVector) :
    metric g (point 0 x) (axis 0) (sliceIn v) = 0 := by
  rw [← Sobolev.sum_coord_axis v,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,CanonicalData.sliceIn_axis,map_smul,metric_axis,P.mixed _ hx,smul_zero]

theorem induced (hx : x ∈ U) (v w : SpatialVector) :
    pairing (g (point 0 x)) (point 0 v) (point 0 w) = v.ofLp ⬝ᵥ first g x *ᵥ w.ofLp := by
  change prepend 0 v.ofLp ⬝ᵥ (g (point 0 x)).val *ᵥ prepend 0 w.ofLp = _
  rw [P.block_eq hx,block_mulVec,prepend_dot]
  simp

theorem first_positive (hx : x ∈ U) : (first g x).PosDef := by
  have hs : (first g x).IsSymm := (symm _).submatrix Fin.succ
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hs) ?_
  intro v hv
  let w : SpatialVector := WithLp.toLp 2 v
  have hn : sliceIn w ≠ 0 :=
    (map_ne_zero_iff _ CanonicalData.slice_injective).mpr fun he => hv (congrArg WithLp.ofLp he)
  obtain ⟨b,hb⟩ := P.frame x hx
  have H := hb.observer_pos (RicciCoordinates.form_symm (symm _)) (P.unit hx) hn
  rw [Observer.form_apply] at H
  change 0 < metric g (point 0 x) (sliceIn w) (sliceIn w) +
    2 * metric g (point 0 x) (sliceIn w) (axis 0) *
    metric g (point 0 x) (sliceIn w) (axis 0) at H
  have hz : metric g (point 0 x) (sliceIn w) (axis 0) = 0 :=
    (RicciCoordinates.form_symm (symm _) _ _).trans (P.orthogonal hx w)
  rw [hz,mul_zero,add_zero,metric_pair,CanonicalData.sliceIn_apply,P.induced hx] at H
  rw [star_trivial]
  exact H

theorem initial (hx : x ∈ U) : g (point 0 x) = g₀ (first g) x := by
  apply Subtype.ext
  rw [P.block_eq hx,g₀,CanonicalData.diag_val,
    CanonicalData.symmetrize_eq (isHermitian_iff_isSymm.mp (P.first_positive hx).isHermitian)]

theorem admissible_at (hx : x ∈ U) : g (point 0 x) ∈ admissible := by
  rw [P.initial hx]
  apply CanonicalData.diag_admissible
  rw [CanonicalData.symmetrize_eq (isHermitian_iff_isSymm.mp (P.first_positive hx).isHermitian)]
  exact P.first_positive hx

theorem inverse (hx : x ∈ U) :
    (g (point 0 x)).val⁻¹ = block (-1) 0 0 (first g x)⁻¹ := by
  have hs := CanonicalData.symmetrize_eq (isHermitian_iff_isSymm.mp (P.first_positive hx).isHermitian)
  have hp : (CanonicalData.symmetrize (first g x)).val.PosDef := hs.symm ▸ P.first_positive hx
  rw [P.initial hx,g₀,CanonicalData.diag_inv hp,hs]

theorem normal_eq (hx : x ∈ U) : normal (g (point 0 x)) = Pi.single 0 1 := by
  funext μ
  cases μ using Fin.cases <;> simp [normal,P.inverse hx]

theorem future_normal (hx : x ∈ U) (S : X)
    (hS : metric g (point 0 x) (axis 0) S < 0) :
    let T := WithLp.toLp 2 (normal (g (point 0 x)))
    T = axis 0 ∧ metric g (point 0 x) T T = -1 ∧ metric g (point 0 x) T S < 0 ∧
      ∀ v, metric g (point 0 x) T (sliceIn v) = 0 := by
  dsimp only
  rw [P.normal_eq hx]
  exact ⟨rfl,P.unit hx,hS,P.orthogonal hx⟩

end HarmonicData
end Curvature.Einstein
