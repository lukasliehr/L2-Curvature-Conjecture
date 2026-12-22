import Curvature.Einstein.BottomConstraints.Regularity
import Curvature.Einstein.Ricci.Within
import Curvature.Exterior.Envelope
import Curvature.Exterior.Scale
import Curvature.Extension.Classical.Notation
import Curvature.Initial.Continuity.Data
import Curvature.Parabolic.Graph.Identities
import Curvature.Weighted.TensorChange.Ellipticity

/-!
# Input to the exterior coefficient estimates

Definitions 70.3 and 70.21 (`st:fm094-1:coefficient-input` and
`st:fm094-1:prefix-input`). The normal metric has a genuine interval
of definition. All face derivatives are within that interval. Slice
integrals use the Riemannian volume and the same metric in every slot.
The annular Hölder bounds use Cartesian partials and Frobenius lengths.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior

open Einstein (X Mat Sym SpatialVector point spacePart)
open Einstein.BottomConstraints (domain coefficients ambient second)
open Initial.Continuity (frame dV tensorLength derivativeLength)
open Parabolic.Graph (gradientLength)
open Sobolev (axis)

/-- Each spatial multi-index carries its own power of the radius. -/
def scaledNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (U : Set SpatialVector) (m : ℕ) (u : SpatialVector → E) : ℝ≥0∞ :=
  ∑ γ : Weighted.JetIndex m, ENNReal.ofReal (R ^ Weighted.degree γ.val) *
    ⨆ x ∈ U, ‖Extension.Classical.classicalPartial γ.val u x‖ₑ

structure Parameters where
  Λ : ℝ
  K : ℝ
  slow : ℝ
  α : ℝ
  jIn : ℕ
  A : ℕ → ℝ
  ellipticity : 1 ≤ Λ
  size : 1 ≤ K
  ratio : 1 ≤ slow
  exponent : α ∈ Ioo (0:ℝ) 1
  inner : 8 ≤ radius jIn
  nonneg : ∀ m, 0 ≤ A m

structure Fields where
  S : ℝ
  n : X → ℝ
  g : X → Sym 3
  e : ℕ → ℝ

namespace Fields

variable (f : Fields)

def D := domain f.S univ
def T := Einstein.BottomConstraints.normal f.n
def spacetime := ambient f.n f.g
def spatial (t : ℝ) (x : SpatialVector) := (f.g (point t x)).val
def k (t : ℝ) (x : SpatialVector) := second f.D f.n f.g (point t x)
def lapse (t : ℝ) (x : SpatialVector) := f.n (point t x)
def dt (t : ℝ) (x : SpatialVector) := fderivWithin ℝ f.n f.D (point t x) (axis 0)
def normalLapse (t : ℝ) (x : SpatialVector) := (f.lapse t x)⁻¹ * f.dt t x
def μ (t : ℝ) := dV (f.spatial t)
def logLength (t : ℝ) := gradientLength (f.spatial t) (Real.log ∘ f.lapse t)

def observer (z u v : X) :=
  f.spacetime z u v + 2 * f.spacetime z (f.T z) u * f.spacetime z (f.T z) v

def observerFrame (z : X) (i : Fin 4) : X :=
  Fin.cases (f.T z) (fun j => point 0 (frame (f.g z).val j)) i

def observerLength {r : ℕ} (z : X) (u : (Fin r → X) → ℝ) : ℝ :=
  Real.sqrt (∑ w : Fin r → Fin 4, u (f.observerFrame z ∘ w) ^ 2)

/-- The last argument of the curvature operator is acted upon.
The test vector occupies the third slot of the lowered curvature. -/
def curvature (z : X) (v : Fin 4 → X) : ℝ :=
  let G := coefficients f.n f.g
  ∑ a, ∑ b, ∑ i, ∑ j, ∑ l, v 0 a * v 1 b * v 2 i * v 3 j * (G z).val i l *
    Einstein.curvatureWithin f.D G z l j a b

def energy (t : ℝ) : ℝ≥0∞ :=
  ((eLpNorm (tensorLength (f.spatial t) (f.k t)) 2 (f.μ t)) ^ 2 +
    (eLpNorm (derivativeLength (f.spatial t) (f.k t)) 2 (f.μ t)) ^ 2) ^ (1/2:ℝ)

def amplitude (j : ℕ) := radius j ^ (-(1/2:ℝ)) * f.e j
def enlarged (η : ℝ) (j : ℕ) := f.amplitude j + η^2 / radius j

open scoped Matrix.Norms.Frobenius in
def initialSize (α : ℝ) (j m : ℕ) :=
  Extension.Classical.holderNorm shell m α (fun z => f.spatial 0 (radius j • z) - 1) +
  Extension.Classical.holderNorm shell m α (fun z => radius j • f.k 0 (radius j • z))

end Fields

variable {p : Parameters} {η : ℝ} {f : Fields}

/-- The outer radius is dyadic by construction. The square sum is
bounded on all finite initial segments, even before summability. -/
structure Input (p : Parameters) (η : ℝ) (f : Fields) : Prop where
  small : η ∈ Icc (0:ℝ) 1
  time : f.S ≤ 1
  geometry : Einstein.BottomConstraints.Data f.S univ f.n f.g
  maximal : ∀ t ∈ Icc 0 f.S, ∀ x, Einstein.ConstraintFields.trace (f.spatial t) (f.k t) x = 0
  bounds : ∀ z ∈ f.D, Weighted.TensorChange.Comparable (f.g z).val p.Λ⁻¹ p.Λ
  lapse : ∀ z ∈ f.D, f.n z ∈ Icc (1/2:ℝ) 1
  six : ∀ t ∈ Icc 0 f.S, MemLp (fun x => 1 - f.lapse t x) 6 (f.μ t)
  grad : ∀ t ∈ Icc 0 f.S, MemLp (gradientLength (f.spatial t) (f.lapse t)) 2 (f.μ t)
  energy : ∀ t ∈ Icc 0 f.S, f.energy t ≤ ENNReal.ofReal (p.K * η)
  deviation : ∀ t ∈ Icc 0 f.S, eLpNorm (fun x => 1 - f.lapse t x) ⊤ (f.μ t) ≤
    ENNReal.ofReal (p.K * η^2)
  log : ∀ t ∈ Icc 0 f.S, eLpNorm (f.logLength t) ⊤ (f.μ t) ≤ ENNReal.ofReal (p.K * η)
  nonneg : ∀ j, 0 ≤ f.e j
  square : ∀ N, ∑ j ∈ Finset.range N, f.e j ^ 2 ≤ (p.K * η) ^ 2
  slow : ∀ j, f.e (j+1) ∈ Icc (p.slow⁻¹ * f.e j) (p.slow * f.e j)
  initial : ∀ j, radius p.jIn ≤ radius j → ∀ m,
    f.initialSize p.α j m ≤ ENNReal.ofReal (p.A m * f.amplitude j)

namespace Input

variable (d : Input p η f)
include d

theorem amplitude_nonneg (j : ℕ) : 0 ≤ f.amplitude j :=
  mul_nonneg (Real.rpow_nonneg (radius_pos j).le _) (d.nonneg j)

theorem amplitude_le (j : ℕ) : f.amplitude j ≤ p.K * η := by
  have hr : 1 ≤ radius j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have he := envelope_entry_le (zero_le_one.trans p.size) d.small.1 d.square j
  exact (mul_le_of_le_one_left (d.nonneg j)
    (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num : -(1/2:ℝ) ≤ 0))).trans
      ((le_abs_self _).trans he)

open scoped Matrix.Norms.L2Operator in
theorem patch {t : ℝ} (ht : t ∈ Icc 0 f.S) :
    Einstein.ConstraintFields.Patch univ (f.spatial t) (f.k t) := by
  have hm : MapsTo (point t) univ f.D :=
    fun _ _ => Einstein.BottomConstraints.mem_domain.mpr ⟨ht,mem_univ _⟩
  have hs : ContDiff ℝ ∞ (point t) :=
    Einstein.spacetime.contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨isOpen_univ,fun i j => (Einstein.symmetric_entry d.geometry.spatial_smooth i j).comp
    hs.contDiffOn hm,fun i j => (d.geometry.second_entry i j).comp hs.contDiffOn hm,
    fun x _ => d.geometry.definite _ (hm (mem_univ x)),fun _ _ => (Einstein.symm _).smul _⟩

theorem weak_second {t : ℝ} (ht : t ∈ Icc 0 f.S) (i j : Fin 3) :
    Einstein.ConstraintFields.WeakEntries ⊤ (fun x => f.k t x i j) :=
  ((d.patch ht).weak_factors).2.1 i j

end Input

/-- The extra prefix assumptions charge the normal derivative of the
lapse in the same energy sum as the second form. -/
structure Prefix (p : Parameters) (η : ℝ) (f : Fields) : Prop where
  input : Input p η f
  inner : radius p.jIn = 8
  six : ∀ t ∈ Icc 0 f.S, MemLp (f.dt t) 6 (f.μ t)
  grad : ∀ t ∈ Icc 0 f.S, MemLp (gradientLength (f.spatial t) (f.dt t)) 2 (f.μ t)
  energy : ∀ t ∈ Icc 0 f.S, f.energy t +
    eLpNorm (gradientLength (f.spatial t) (f.normalLapse t)) 2 (f.μ t) ≤
      ENNReal.ofReal (p.K * η)

end Curvature.Exterior
