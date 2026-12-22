import Curvature.Connection.Classes.Lists
import Curvature.Connection.Equations.Coulomb

/-!
# The product of all vacuum Coulomb frames

The lists in Propositions `st:connection:A0` and `st:connection:TA0` are
fixed before the setting. The relations of a frame algebra are equations, so
the product of all vacuum Coulomb frames is again one. A formula in the
product has one list, and the projection to each factor is a morphism that
preserves the list.
-/

open Matrix
open scoped LaurentPolynomial
noncomputable section

namespace Curvature.Connection

universe u v
local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

/-- An algebra map that preserves derivations, connection and lapse. -/
structure Hom {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B']
    (E : FrameAlgebra B) (E' : FrameAlgebra B') where
  map : B →ₐ[ℝ] B'
  D (μ : Fin 4) (x : B) : map (E.D μ x) = E'.D μ (map x)
  A (μ u v : Fin 4) : map (E.A μ u v) = E'.A μ u v
  n : map E.n = E'.n

namespace Hom

variable {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B']
    {E : FrameAlgebra B} {E' : FrameAlgebra B'} (φ : Hom E E')

/-- The action on matrix entries. -/
def mat (U : Mat₄ B) : Mat₄ B' := U.map φ.map

theorem mat_apply (U : Mat₄ B) (i j : Fin 4) : φ.mat U i j = φ.map (U i j) := rfl

theorem mat_add (U V : Mat₄ B) : φ.mat (U + V) = φ.mat U + φ.mat V :=
  Matrix.map_add _ (map_add φ.map) _ _
theorem mat_sub (U V : Mat₄ B) : φ.mat (U - V) = φ.mat U - φ.mat V :=
  Matrix.map_sub _ (map_sub φ.map) _ _
theorem mat_zero : φ.mat (0 : Mat₄ B) = 0 := Matrix.map_zero _ (map_zero φ.map)
theorem mat_sum {ι : Type*} (s : Finset ι) (U : ι → Mat₄ B) :
    φ.mat (∑ i ∈ s, U i) = ∑ i ∈ s, φ.mat (U i) := by
  ext i j
  simp only [mat_apply, Matrix.sum_apply, map_sum]
theorem mat_smul (b : B) (U : Mat₄ B) : φ.mat (b • U) = φ.map b • φ.mat U := by
  ext i j
  exact map_mul φ.map b _
theorem mat_real (c : ℝ) (U : Mat₄ B) : φ.mat (c • U) = c • φ.mat U := by
  ext i j
  exact map_smul φ.map c _
theorem mat_mul (U V : Mat₄ B) : φ.mat (U * V) = φ.mat U * φ.mat V :=
  Matrix.map_mul (f := φ.map.toRingHom)
theorem mat_lie (U V : Mat₄ B) : φ.mat ⁅U, V⁆ = ⁅φ.mat U, φ.mat V⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mat_sub, mat_mul, mat_mul]
theorem mat_D (μ : Fin 4) (U : Mat₄ B) : φ.mat (matD (E.D μ) U) = matD (E'.D μ) (φ.mat U) := by
  ext i j
  exact φ.D μ _
theorem mat_A (μ : Fin 4) : φ.mat (E.A μ) = E'.A μ := by
  ext i j
  exact φ.A μ i j

theorem T (x : B) : φ.map (E.T x) = E'.T (φ.map x) := φ.D 0 x
theorem d (i : Fin 3) (x : B) : φ.map (E.d i x) = E'.d i (φ.map x) := φ.D i.succ x
theorem β (l : Fin 3) : φ.map (E.β l) = E'.β l := by
  rw [FrameAlgebra.β, FrameAlgebra.β, map_sum]
  exact Finset.sum_congr rfl fun i _ => φ.A i.succ l.succ i.succ

theorem mat_F (μ ν : Fin 4) : φ.mat (E.F μ ν) = E'.F μ ν := by
  simp only [FrameAlgebra.F, cartanForm, mat_add, mat_sub, mat_sum, mat_smul, mat_lie, mat_D,
    mat_A, map_sub, φ.A]

theorem lap (x : B) : φ.map (E.lap x) = E'.lap (φ.map x) := by
  simp only [FrameAlgebra.lap, FrameAlgebra.div, map_sub, map_sum, map_mul, φ.d, φ.β]

theorem mat_S : φ.mat E.S = E'.S := by
  simp only [FrameAlgebra.S, FrameAlgebra.divM, mat_sub, mat_sum, mat_smul, φ.β, mat_A]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ =>
    (φ.mat_D i.succ _).trans (congrArg (matD (E'.D i.succ)) (φ.mat_A i.succ)))

theorem mat_yang (ν : Fin 4) :
    φ.mat (E.dtwoM E.F ν + E.contraction ν) = E'.dtwoM E'.F ν + E'.contraction ν := by
  simp only [FrameAlgebra.dtwoM, FrameAlgebra.contraction, mat_add, mat_sum, mat_real, mat_sub,
    mat_smul, mat_D, mat_F, mat_A, mat_lie, φ.A]

theorem value (S : Family) (h : S.Index) : φ.map (E.value S h) = E'.value S h := by
  induction S with
  | space => exact φ.A _ _ _
  | time => exact φ.A _ _ _
  | accel => exact φ.A _ _ _
  | curv => exact congrArg (fun U : Mat₄ B' => U h.2.2.1 h.2.2.2) (φ.mat_F h.1 h.2.1)
  | lapse => exact (φ.d _ _).trans (congrArg (E'.d h) ((φ.T _).trans (congrArg E'.T φ.n)))
  | union S S' hS hS' =>
    rcases h with h | h
    exacts [hS h, hS' h]
  | prod S S' hS hS' => exact (map_mul φ.map _ _).trans (congrArg₂ (· * ·) (hS h.1) (hS' h.2))
  | d S hS => exact (φ.d _ _).trans (congrArg (E'.d h.1) (hS h.2))
  | T S hS => exact (φ.T _).trans (congrArg E'.T (hS h))

theorem zpow (r : ℤ) : φ.map ((E.n ^ r : Bˣ) : B) = ((E'.n ^ r : B'ˣ) : B') := by
  have h : Units.map (φ.map : B →* B') (E.n ^ r) = Units.map (φ.map : B →* B') E.n ^ r :=
    map_zpow _ _ _
  rw [show Units.map (φ.map : B →* B') E.n = E'.n from Units.ext φ.n] at h
  exact congrArg Units.val h

theorem coef (b : ℝ[T;T⁻¹]) : φ.map (E.coef b) = E'.coef b := by
  induction b using LaurentPolynomial.induction_on' with
  | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]
  | C_mul_T r c =>
    rw [map_mul, map_mul, map_mul, E.coef_C, E'.coef_C, E.coef_T, E'.coef_T, φ.zpow,
      AlgHom.commutes]

/-- Morphisms preserve evaluations of source lists. -/
theorem eval {S : Family} (L : SourceList S) : φ.map (E.eval L) = E'.eval L := by
  rw [FrameAlgebra.eval, FrameAlgebra.eval, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by
    rw [Function.comp_apply, map_mul, φ.coef, φ.value])

end Hom

namespace FrameAlgebra

variable {ι : Type v} {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra ℝ (B i)]

/-- Componentwise derivations on a product. -/
def piDer (δ : ∀ i, Derivation ℝ (B i) (B i)) : Derivation ℝ (∀ i, B i) (∀ i, B i) :=
  Derivation.mk' (LinearMap.pi fun i => (δ i : B i →ₗ[ℝ] B i) ∘ₗ LinearMap.proj i)
    fun x y => funext fun i => (δ i).leibniz (x i) (y i)

theorem piDer_apply (δ : ∀ i, Derivation ℝ (B i) (B i)) (x : ∀ i, B i) (i : ι) :
    piDer δ x i = δ i (x i) := rfl

theorem cartan_pi (E : ∀ i, FrameAlgebra (B i)) (μ ν u v : Fin 4) (i : ι) :
    cartanForm (fun μ => piDer fun i => (E i).D μ) (fun μ => Matrix.of fun u v i => (E i).A μ u v)
      μ ν u v i = (E i).F μ ν u v := by
  simp only [F, cartanForm, Ring.lie_def, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, matD_apply, piDer_apply, smul_eq_mul,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]

/-- The product of a family of frame algebras. -/
def pi (E : ∀ i, FrameAlgebra (B i)) : FrameAlgebra (∀ i, B i) where
  D μ := piDer fun i => (E i).D μ
  A μ := Matrix.of fun u v i => (E i).A μ u v
  n := MulEquiv.piUnits.symm fun i => (E i).n
  diag μ := funext fun i => (E i).diag μ
  rot μ l j := funext fun i => (E i).rot μ l j
  boost μ l := funext fun i => (E i).boost μ l
  symm l j := funext fun i => (E i).symm l j
  maximal := funext fun i => by
    rw [Finset.sum_apply]
    exact (E i).maximal
  lapse l := funext fun i => (E i).lapse l
  bracket μ ν f := funext fun i => by
    rw [Finset.sum_apply]
    exact (E i).bracket μ ν (f i)
  ricci μ ν := funext fun i => by
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [cartan_pi]
    exact (E i).ricci μ ν

/-- Projection to one factor. -/
def proj (E : ∀ i, FrameAlgebra (B i)) (i : ι) : Hom (pi E) (E i) where
  map := Pi.evalAlgHom ℝ B i
  D _ _ := rfl
  A _ _ _ := rfl
  n := rfl

variable {E : ∀ i, FrameAlgebra (B i)}

/-- Matrices over a product agree when all projections agree. -/
theorem mat_ext {U V : Mat₄ (∀ i, B i)} (h : ∀ i, (proj E i).mat U = (proj E i).mat V) : U = V :=
  Matrix.ext fun u v => funext fun i => congrArg (fun W : Mat₄ (B i) => W u v) (h i)

theorem Vacuum.pi (h : ∀ i, (E i).Vacuum) : (pi E).Vacuum where
  ricci μ ν := funext fun i => by
    rw [Finset.sum_apply]
    exact (Finset.sum_congr rfl fun l _ => cartan_pi E l μ l ν i).trans ((h i).ricci μ ν)
  yang ν := mat_ext (E := E) fun i => by rw [Hom.mat_yang, Hom.mat_zero, (h i).yang ν]

theorem Coulomb.pi (h : ∀ i, (E i).Coulomb) : (pi E).Coulomb := fun l j => funext fun i =>
  (congrArg (fun U : Mat₄ (B i) => U l.succ j.succ) (proj E i).mat_S).trans (h i l j)

end FrameAlgebra

/-! ### The universal vacuum Coulomb frame -/

/-- A vacuum frame algebra in the Coulomb gauge. -/
structure Model where
  carrier : Type u
  [ring : CommRing carrier]
  [algebra : Algebra ℝ carrier]
  frame : FrameAlgebra carrier
  vacuum : frame.Vacuum
  coulomb : frame.Coulomb

attribute [instance] Model.ring Model.algebra

/-- The product of all vacuum Coulomb frames in one universe. -/
def universal : FrameAlgebra (∀ m : Model.{u}, m.carrier) := .pi fun m => m.frame

/-- The projection of the universal frame to a given one. -/
def Model.proj (m : Model.{u}) : Hom universal.{u} m.frame := FrameAlgebra.proj _ m

theorem universal_vacuum : universal.{u}.Vacuum := .pi fun m => m.vacuum
theorem universal_coulomb : universal.{u}.Coulomb := .pi fun m => m.coulomb

end Curvature.Connection
