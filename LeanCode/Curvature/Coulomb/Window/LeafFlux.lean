import Curvature.Coulomb.Restart.VectorBochner
import Curvature.Coulomb.Window.CoordinateDivergence
import Curvature.Coulomb.Window.Spaces

/-!
# The flux operator of a leaf

For Proposition `st:coulomb-restart:inverse-prop`. On a leaf with metric `g` in the global chart
the matrix field `q = √(det g) g⁻¹` acts on the components of one-forms. The intrinsic `L²`
pairing of one-forms is the Euclidean pairing with `q`, and the divergence tested with a
function `w` is `-⟪qF, Dw⟫` in `L²(ℝ³)`. The divergence of `F` vanishes if and only if `qF` is
orthogonal to all gradients.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open CoordinateDensity (matrix density)
open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Connection.Buffer (Cb zero)
open Einstein.Iteration (productL2 productL2_ae)
open Sobolev (axis classicalGradient)
open Sobolev.Homogeneous (gradientClosure testGradient testGradient_ae)
open Window (EquivalentNorm mulH value_mulH)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

section Matrices

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A matrix acting on the components of a one-form with values in `V`. -/
def fluxAct : Mat₃ →L[ℝ] Form V →L[ℝ] Form V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := fun F => WithLp.toLp 2 fun i => ∑ j, A i j • F j
          map_add' := fun F G => PiLp.ext fun i => by
            change ∑ j, A i j • (F j + G j) = ∑ j, A i j • F j + ∑ j, A i j • G j
            simp only [smul_add, Finset.sum_add_distrib]
          map_smul' := fun c F => PiLp.ext fun i => by
            change ∑ j, A i j • (c • F j) = c • ∑ j, A i j • F j
            simp only [Finset.smul_sum, smul_comm c] }
      map_add' := fun A B => ContinuousLinearMap.ext fun F => PiLp.ext fun i => by
        change ∑ j, (A i j + B i j) • F j = ∑ j, A i j • F j + ∑ j, B i j • F j
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c A => ContinuousLinearMap.ext fun F => PiLp.ext fun i => by
        change ∑ j, (c * A i j) • F j = c • ∑ j, A i j • F j
        simp only [Finset.smul_sum, mul_smul] }

variable {V}

theorem fluxAct_apply (A : Mat₃) (F : Form V) (i : Fin 3) :
    fluxAct V A F i = ∑ j, A i j • F j := rfl

theorem fluxAct_inner (A : Mat₃) (F G : Form V) :
    ⟪fluxAct V A F, G⟫ = ∑ i, ∑ j, A i j * ⟪F j, G i⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fluxAct_apply, sum_inner]
  exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _

theorem fluxAct_symm {A : Mat₃} (hA : A.IsSymm) (F G : Form V) :
    ⟪fluxAct V A F, G⟫ = ⟪F, fluxAct V A G⟫ := by
  rw [real_inner_comm (fluxAct V A G) F, fluxAct_inner, fluxAct_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, hA.apply]

theorem fluxAct_mul (A B : Mat₃) (F : Form V) :
    fluxAct V (A * B) F = fluxAct V A (fluxAct V B F) := by
  refine PiLp.ext fun i => ?_
  rw [fluxAct_apply, fluxAct_apply]
  simp only [fluxAct_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem fluxAct_one (F : Form V) : fluxAct V 1 F = F := by
  refine PiLp.ext fun i => ?_
  rw [fluxAct_apply]
  simp [Matrix.one_apply]

/-- The density times the pairing of two one-forms. -/
theorem density_pair {g : BilinearField I X} (hg : IsRiemannian I g) (F W : X → Form V) (x : X) :
    density g x * pair hg (fieldOne F) (fieldOne W) x = ⟪fluxAct V (flux g x) (F x), W x⟫ := by
  rw [pair_refl hg, fluxAct_inner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry_fieldOne, entry_fieldOne, flux_entry, mul_assoc]
  have hs := (matrix_symm hg x).inv.apply i j
  rw [hs]

end Matrices

/-- A slice in global coordinates with the Sobolev inequality (S), the Ricci bound (K) and a flux
matrix with bounded first derivatives. -/
structure RegularLeaf (C_S K : ℝ) extends CoordinateLeaf where
  coefficient : Cb 1 Mat₃
  coefficient_eq : Cb.field coefficient = flux g
  slice : IsSlice riem
  sobolev : IsSobolev riem C_S
  nonneg : 0 ≤ K
  ricci : IsRicci riem K

/-- Every leaf of a window is a regular leaf. -/
def WindowData.regularLeaf {a b C_S K C_A : ℝ} (D : WindowData a b C_S K C_A) {t : ℝ}
    (ht : t ∈ Icc a b) : RegularLeaf C_S K where
  toCoordinateLeaf := D.leaf ht
  coefficient := (D.flux_path 1).choose t
  coefficient_eq := (D.flux_path 1).choose_spec.2 t ht
  slice := D.slice ht
  sobolev := D.sobolev t ht
  nonneg := zero_le_one.trans D.one_le_K
  ricci := D.ricci t ht

/-- A smooth function of compact support on the manifold `ℝ³` as a test function. -/
def ofTests {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : Tests X V) :
    Sobolev.Homogeneous.Test V :=
  ⟨w.val, contMDiff_iff_contDiff.mp (Tests.smooth w), Tests.compact w, subset_univ _⟩

theorem ofTests_coe {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : Tests X V) :
    ⇑(ofTests w) = w.val := rfl

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K) (V : Type*) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The flux operator `F ↦ qF` in `L²(ℝ³)`. -/
def fluxL : L2Field (Form V) →L[ℝ] L2Field (Form V) :=
  productL2 (fluxAct V) (Cb.read (zero 1) S.coefficient)

/-- The flux operator in `H¹(ℝ³)`. -/
def fluxH : H1 ℝ (Form V) →L[ℝ] H1 ℝ (Form V) := mulH (fluxAct V) S.coefficient

variable {V}

theorem fluxL_ae (G : L2Field (Form V)) :
    ⇑(S.fluxL V G) =ᵐ[volume] fun x => fluxAct V (flux S.g x) (G x) := by
  have h := productL2_ae (fluxAct V) (Cb.read (zero 1) S.coefficient) G
  have he : ⇑(Cb.read (zero 1) S.coefficient) = flux S.g := S.coefficient_eq
  rw [he] at h
  exact h

theorem fluxH_value (G : H1 ℝ (Form V)) : (S.fluxH V G).value = S.fluxL V G.value := by
  refine Lp.ext ((value_mulH (fluxAct V) S.coefficient G).trans ?_)
  rw [S.coefficient_eq]
  exact (S.fluxL_ae G.value).symm

theorem flux_symm (x : X) : (flux S.g x).IsSymm :=
  (coefficient_bounds S.riem S.one_le S.comparable x).1

theorem fluxL_symm (F G : L2Field (Form V)) : ⟪S.fluxL V F, G⟫ = ⟪F, S.fluxL V G⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [S.fluxL_ae F, S.fluxL_ae G] with x hF hG
  rw [hF, hG]
  exact fluxAct_symm (S.flux_symm x) _ _

/-- The intrinsic `L²` norm of a one-form in terms of the flux operator. -/
theorem size_sq_flux (G : L2Field (Form V)) :
    size S.riem 2 (fieldOne G) ^ 2 = ⟪S.fluxL V G, G⟫ := by
  have hm := (S.one_mem G).memLp
  rw [size_sq S.riem hm, integral_density S.riem, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [S.fluxL_ae G] with x hx
  rw [hx, ← density_pair S.riem, pair, Sequence.Bundle.pair_self]
  rfl

/-- The divergence tested with a function. -/
theorem divergence_flux (G : L2Field (Form V)) (w : Tests X V) :
    divergence S.riem (fieldOne G) w = -⟪S.fluxL V G, testGradient ℝ (ofTests w)⟫ := by
  rw [divergence, integral_density S.riem, L2.inner_def, differential_fieldOne]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [S.fluxL_ae G, testGradient_ae ℝ (ofTests w)] with x hx hw
  rw [hx, hw]
  exact density_pair S.riem _ _ x

end RegularLeaf

section Orthogonal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A field is orthogonal to all gradients if it is orthogonal to the gradients of tests. -/
theorem mem_orthogonal_iff (G : L2Field (Form V)) : G ∈ (gradientClosure ℝ V)ᗮ ↔
    ∀ φ : Sobolev.Homogeneous.Test V, ⟪G, testGradient ℝ φ⟫ = 0 := by
  rw [gradientClosure, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  constructor
  · exact fun h φ => h _ ⟨φ, rfl⟩
  · rintro h _ ⟨φ, rfl⟩
    exact h φ

end Orthogonal

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Two one-forms have the same divergence if and only if the flux of the difference is
orthogonal to all gradients. -/
theorem divergence_iff (F G : L2Field (Form V)) :
    (∀ w : Tests X V, divergence S.riem (fieldOne F) w = divergence S.riem (fieldOne G) w) ↔
      S.fluxL V (F - G) ∈ (gradientClosure ℝ V)ᗮ := by
  rw [mem_orthogonal_iff]
  constructor
  · intro h φ
    have hh := h (toTests φ)
    rw [divergence_flux, divergence_flux, neg_inj] at hh
    rw [map_sub, inner_sub_left, sub_eq_zero]
    exact hh
  · intro h w
    have hh := h (ofTests w)
    rw [map_sub, inner_sub_left, sub_eq_zero] at hh
    rw [divergence_flux, divergence_flux, hh]

end RegularLeaf
end Curvature.Coulomb
