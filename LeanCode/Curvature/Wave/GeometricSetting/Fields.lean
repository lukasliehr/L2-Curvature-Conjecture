import Curvature.Wave.GeometricSetting.Observer
import Curvature.Wave.GeometricSetting.Regularity
import Curvature.Tensor.Derivative.Slots
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The scalar wave current in coordinates

Definition 18.12 (`st:wave:geometric-setting`). The first lower slot is the
direction of covariant differentiation. Thus each subsequent derivative
acts on all previous directions, even at a time face.
-/

open Matrix MeasureTheory Module
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d m r s : ℕ}

def volumeForm (G : Mat (d+1)) :
    AlternatingMap ℝ (Vec (d+1)) ℝ (Fin (d+1)) :=
  ρ G • (Pi.basisFun ℝ (Fin (d+1))).det

theorem volumeForm_apply (G : Mat (d+1)) (v : Fin (d+1) → Vec (d+1)) :
    volumeForm G v = ρ G * (Matrix.of fun i j => v j i).det := by
  rw [volumeForm,AlternatingMap.smul_apply,smul_eq_mul,Basis.det_apply]
  congr 2

variable (M : CoordinateMetric d)

def Slices : Prop := ∀ p ∈ M.domain.carrier, Spacelike (M.g p)

structure Multiplier (X : Point d → Vec (d+1)) : Prop where
  smooth : M.domain.Smooth X
  future : ∀ p ∈ M.domain.carrier, Future (M.g p) (X p)
  unit : ∀ p ∈ M.domain.carrier, pair (M.g p) (X p) (X p) = -1

def measure : Measure (Point d) :=
  (volume.restrict M.domain.carrier).withDensity (fun p => ENNReal.ofReal (ρ (M.g p)))

def firstKind (p : Point d) (i : Fin (d+1)) : Mat (d+1) :=
  Matrix.of fun k j =>
    (M.domain.derivative i M.g p j k + M.domain.derivative j M.g p i k -
      M.domain.derivative k M.g p i j) / 2

/-- `Γ p i k j` is Γᵏᵢⱼ. -/
def Γ (p : Point d) (i : Fin (d+1)) : Mat (d+1) :=
  (M.g p)⁻¹ * M.firstKind p i

theorem christoffel (p : Point d) (i k j : Fin (d+1)) :
    M.Γ p i k j = 1 / 2 * ∑ l, (M.g p)⁻¹ k l *
      (M.domain.derivative i M.g p j l + M.domain.derivative j M.g p i l -
        M.domain.derivative l M.g p i j) := by
  rw [Γ,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [firstKind,Matrix.of_apply]; ring

/-- The same mixed tensor action as in Definition 10.22. -/
def tensorD (W : Point d → Tensor.Entries (Fin (d+1)) r s) (p : Point d) :
    Tensor.Entries (Fin (d+1)) r (s+1) :=
  Matrix.of fun I J =>
    Tensor.covar (M.Γ p (J 0)) (W p)
      (Matrix.of fun K L => M.domain.derivative (J 0) (fun q => W q K L) p) I (Fin.tail J)

theorem tensorD_apply (W : Point d → Tensor.Entries (Fin (d+1)) r s) (p : Point d)
    (I : Fin r → Fin (d+1)) (i : Fin (d+1)) (J : Fin s → Fin (d+1)) :
    M.tensorD W p I (Fin.cons i J) = M.domain.derivative i (fun q => W q I J) p +
      (∑ a, ∑ k, M.Γ p i (I a) k * W p (Function.update I a k) J) -
      ∑ a, ∑ k, M.Γ p i k (J a) * W p I (Function.update J a k) := by
  simp only [tensorD,Matrix.of_apply,Fin.cons_zero,Fin.tail_cons,Tensor.covar_apply]

def vectorD (X : Point d → Vec (d+1)) (p : Point d) (i : Fin (d+1)) : Vec (d+1) :=
  M.domain.derivative i X p + M.Γ p i *ᵥ X p

def covectorD (A : Point d → Vec (d+1)) (p : Point d) (i : Fin (d+1)) : Vec (d+1) :=
  M.domain.derivative i A p - (M.Γ p i)ᵀ *ᵥ A p

def lowerD (Q : Point d → Mat (d+1)) (p : Point d) (i : Fin (d+1)) : Mat (d+1) :=
  M.domain.derivative i Q p - (M.Γ p i)ᵀ * Q p - Q p * M.Γ p i

def upperD (Q : Point d → Mat (d+1)) (p : Point d) (i : Fin (d+1)) : Mat (d+1) :=
  M.domain.derivative i Q p + M.Γ p i * Q p + Q p * (M.Γ p i)ᵀ

def divergence (J : Point d → Vec (d+1)) (p : Point d) :=
  ∑ i, M.vectorD J p i i

def densityDivergence (J : Point d → Vec (d+1)) (p : Point d) :=
  (ρ (M.g p))⁻¹ * ∑ i, M.domain.derivative i (fun q => ρ (M.g q) * J q i) p

def divergenceLower (Q : Point d → Mat (d+1)) (p : Point d) : Vec (d+1) :=
  fun j => ∑ i, ∑ k, (M.g p)⁻¹ i k * M.lowerD Q p i k j

def differential (φ : Point d → ℝ) (p : Point d) : Vec (d+1) :=
  fun i => M.domain.derivative i φ p

def gradient (φ : Point d → ℝ) (p : Point d) : Vec (d+1) :=
  raise (M.g p) (M.differential φ p)

def hessian (φ : Point d → ℝ) (p : Point d) : Mat (d+1) :=
  Matrix.of fun i => M.covectorD (M.differential φ) p i

def scalarBox (φ : Point d → ℝ) := M.densityDivergence (M.gradient φ)

def Q (φ : Point d → ℝ) (p : Point d) := stress (M.g p) (M.differential φ p)

def deformation (X : Point d → Vec (d+1)) (p : Point d) : Mat (d+1) :=
  let DX := M.covectorD (fun q => lower (M.g q) (X q)) p
  Matrix.of fun i j => DX i j + DX j i

def raiseBoth (G P : Mat m) := G⁻¹ * P * G⁻¹

def current (φ : Point d → ℝ) (X : Point d → Vec (d+1)) (p : Point d) : Vec (d+1) :=
  -raise (M.g p) (M.Q φ p *ᵥ X p)

theorem current_raised (φ : Point d → ℝ) (X : Point d → Vec (d+1))
    {p : Point d} (hp : p ∈ M.domain.carrier) :
    M.current φ X p = -(raiseBoth (M.g p) (M.Q φ p) *ᵥ lower (M.g p) (X p)) := by
  rw [current,raise,raiseBoth,lower,← mulVec_mulVec,← mulVec_mulVec,
    mulVec_mulVec (X p) (M.g p)⁻¹ (M.g p),(M.lorentz p hp).left,one_mulVec]

theorem flux (φ : Point d → ℝ) (X : Point d → Vec (d+1))
    {p : Point d} (hp : p ∈ M.domain.carrier) (Y : Vec (d+1)) :
    -pair (M.g p) (M.current φ X p) Y = pair (M.Q φ p) Y (X p) := by
  rw [current,map_neg,LinearMap.neg_apply,neg_neg,pair_raise (M.lorentz p hp),
    dotProduct_comm,pair_apply]

end Curvature.Wave.CoordinateMetric
