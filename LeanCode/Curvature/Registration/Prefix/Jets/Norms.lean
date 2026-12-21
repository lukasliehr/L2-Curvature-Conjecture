import Curvature.Registration.Prefix.Jets.Components
import Curvature.Registration.Prefix.HarmonicCap
import Curvature.Registration.Prefix.Physical
import Curvature.Registration.Family.Caps.Norms

/-!
# Scalar jet energies and unweighted curvature flux

Items (1)–(3) of `jet:setting`. The two fluxes have distinct
measures. The scalar flux retains the lapse, while the algebraic
insertion into the first curvature slot uses the time integral of
section area. All quantities remain in extended order.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Angular (Sphere)
open Harmonic (X volumeMeasure)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
attribute [local instance] Temporal.Space.leaf_countable

namespace StripWindow
variable {K v₀ : ℝ} (W : StripWindow K v₀)

def jetSize (p : ℕ) (t : W.J) := ∑ i ∈ Finset.range (p+1),
  eLpNorm ((W.scaledLeaf t W.scale).WLength i) 2 (W.leafVolume t)

theorem jetSize_eq (p : ℕ) (t : W.J) :
    W.jetSize p t = ∑ i ∈ Finset.range (p+1), ENNReal.ofReal (W.r ^ ((i:ℝ)+1/2)) *
      W.dev.space.observerSize t i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (Scaling.curvature_norms (W.dev.space.spacelike t) b₀ W.scale i univ).1
  rw [Measure.restrict_univ,Measure.restrict_univ,IsLorentzian.observerL2_eq_eLpNorm,
    IsLorentzian.observerL2_eq_eLpNorm] at h
  exact h

theorem jetSize_zero (t : W.J) :
    W.jetSize 0 t = ENNReal.ofReal (√W.r) * W.dev.curvatureSize t := by
  rw [W.jetSize_eq,Finset.sum_range_one,Nat.cast_zero,zero_add,← Real.sqrt_eq_rpow]
  rfl

theorem jetSize_zero_finite (t : W.J) (ht : t ∈ W.U) : W.jetSize 0 t < ⊤ := by
  rw [W.jetSize_zero]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((W.window.curvature.bound t ht).1.trans_lt ENNReal.ofReal_lt_top)

theorem jetSize_initial : W.jetSize 0 W.a < ⊤ := W.jetSize_zero_finite W.a W.left

end StripWindow

namespace PhysicalPrefix

variable {K v₀ T₀ η r : ℝ} {m : ℕ} (X : PhysicalPrefix K v₀ T₀ η r m)

theorem jetSize (a b : X.W.J) (hab : a < b) (p : ℕ) (t : X.W.J) :
    (X.intervalWindow a b hab).jetSize p t = X.hₑ p t := by
  rw [StripWindow.jetSize_eq,X.hₑ_eq,X.intervalWindow_scale]
  rfl

end PhysicalPrefix

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

theorem H_le_size (p : ℕ) : I.H p ≤ W.jetSize p W.b := by
  rw [W.jetSize_eq]
  exact I.harmonic_cap p

def jetInput (p : ℕ) := I.inputNorm (I.cap.R.w (p-1))
def Y (p : ℕ) := I.jetInput p + I.energySize (I.cap.R.w (p-1)) + I.faceSize (I.cap.R.w (p-1))
def totalY (p : ℕ) := ∑ d ∈ Finset.Icc 1 p, I.Y d

def slotFlux (q : ℕ) (P : UnitPhase I.cap.R) (θ : Sphere) (v : ℝ) :=
  eLpNorm (fun x : P.face θ v => Regional.length I.cap.R (I.cap.R.insertL q P θ) x.val)
    2 ((unweightedMeasure P θ v).restrict (Subtype.val ⁻¹' I.D))

def Gq (q : ℕ) := ⨆ i, ⨆ θ, ⨆ v, I.slotFlux q (I.cap.B.phases i) θ v

theorem jet_smooth (q : ℕ) : I.Smooth (I.cap.R.w q) := I.cap.R.w_near q _

theorem Y_le_total {p j : ℕ} (hp : 1 ≤ p) (hj : p ≤ j) :
    I.Y p ≤ I.totalY j := Finset.single_le_sum (f := I.Y) (fun _ _ => zero_le)
      (Finset.mem_Icc.mpr ⟨hp,hj⟩)

theorem totalY_mono : Monotone I.totalY := by
  intro i j h
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl h)

end Family.Base
end Curvature.Registration
