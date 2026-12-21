import Curvature.Parabolic.GraphCoefficients
import Curvature.Einstein.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The finite-dimensional graph coefficient map

All five symmetric matrices are measured in Frobenius norm.
The outer and inner products here use the sum norm. The map
is set to zero outside its specified open domain.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open RicciCoordinates (Mat Jet form)
open Einstein (Sym symm symmetric)

abbrev Slot := Fin 3 ⊕ Fin 2
abbrev Matrices := PiLp 1 fun _ : Slot => Sym 3
abbrev Input := WithLp 1 (Matrices × Plane)
abbrev Output := WithLp 1 (Sym 2 × ℝ)

def project (n : ℕ) : Mat n →L[ℝ] Sym n :=
  (selfAdjoint.submodule ℝ (Mat n)).subtype.leftInverse.toContinuousLinearMap

theorem project_eq {n : ℕ} {A : Mat n} (hA : A.IsSymm) : (project n A).val = A :=
  congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj
    (selfAdjoint.submodule ℝ (Mat n)).ker_subtype (symmetric A hA))

def matrix (i : Slot) : Input →L[ℝ] Mat 3 :=
  (selfAdjoint.submodule ℝ (Mat 3)).subtypeL ∘L
    (PiLp.proj 1 (fun _ : Slot => Sym 3) i) ∘L (WithLp.fstL 1 ℝ Matrices Plane)

def G := matrix (.inr 0)
def K := matrix (.inr 1)
def D (z : Input) : Jet 3 := fun i => matrix (.inl i) z
def P := WithLp.sndL 1 ℝ Matrices Plane

def pair : Mat 2 × ℝ →L[ℝ] Output :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ (Sym 2) ℝ).symm.toContinuousLinearMap ∘L
    (project 2).prodMap (.id ℝ ℝ)

theorem matrix_symm (i : Slot) (z : Input) : (matrix i z).IsSymm :=
  symm (z.fst i)

theorem G_symm (z : Input) : (G z).IsSymm := matrix_symm _ _

theorem input_norm (z : Input) :
    ‖z‖ = (∑ i, ‖D z i‖) + (‖G z‖ + ‖K z‖) + ‖P z‖ := by
  rw [WithLp.prod_norm_eq_of_L1,PiLp.norm_eq_of_L1,Fintype.sum_sum_type,Fin.sum_univ_two]
  rfl

theorem output_norm (u : Output) : ‖u‖ = ‖u.fst.val‖ + |u.snd| :=
  (WithLp.prod_norm_eq_of_L1 u).trans (congrArg (‖u.fst‖ + ·) (Real.norm_eq_abs u.snd))

def gram (z : Input) := gamma (G z) (P z)
def radicand (z : Input) := form (G z)⁻¹ (q (P z)) (q (P z))
def V : Set Input := {z | (G z).det ≠ 0 ∧ (gram z).det ≠ 0 ∧ 0 < radicand z}

def raw (z : Input) := pair ((gram z)⁻¹ - 1,B (G z) (D z) (K z) (P z) - 1)
def coeff : Input → Output := V.indicator raw

theorem mem_of_positive {z : Input} (h : (G z).PosDef) : z ∈ V :=
  ⟨h.det_pos.ne',(gamma_positive h _).det_pos.ne',form_positive h.inv (q_ne _)⟩

theorem coeff_apply {z : Input} (hz : z ∈ V) :
    (coeff z).fst.val = (gram z)⁻¹ - 1 ∧
    (coeff z).snd = B (G z) (D z) (K z) (P z) - 1 := by
  rw [coeff,indicator_of_mem hz]
  exact ⟨project_eq ((gamma_symm (G_symm z) (P z)).inv.sub Matrix.isSymm_one),rfl⟩

theorem coeff_outside {z : Input} (hz : z ∉ V) : coeff z = 0 := indicator_of_notMem hz _

end Curvature.Parabolic.Graph.Coefficient
