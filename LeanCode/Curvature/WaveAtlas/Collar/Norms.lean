import Curvature.WaveAtlas.Collar.Domains
import Curvature.Sobolev.Directional
import Curvature.WaveAtlas.Notation.Equations

/-!
# Arrays and norms of the mixed wave collar

Definition `st:graph-a:setting`. Ordered spacetime derivatives
include the time coordinate, at fixed wave position. The Sobolev
square sums count each spatial multi-index once. In every separate
Lebesgue norm the Euclidean length is taken before integrating.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
open NormalFoliation (Data)
open Einstein (point spacetime)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "Q₄" => 𝓘(ℝ,Einstein.X)


open Sobolev (axis)

abbrev Ordered (j : ℕ) := EuclideanSpace ℝ ((Fin j → Fin 4) × Fin 4 × Fin 4)

namespace WaveMap

variable {p : CollarParameters} {D : MaximalData} {d : Data (E := X) p.interval D.M}
    {ψ : OpenPartialHomeomorph D.M X} {U : Set D.M} (χ : WaveMap d ψ U)

def ordered (j : ℕ) (w : Einstein.X) : Ordered j :=
  WithLp.toLp 2 fun a => Sobolev.directional (List.ofFn (axis ∘ a.1))
    (fun z => (χ.G z).val a.2.1 a.2.2) w

theorem ordered_zero (w : Einstein.X) (a : Fin 0 → Fin 4) (i k : Fin 4) :
    χ.ordered 0 w (a,i,k) = (χ.G w).val i k := by
  simp [ordered,Sobolev.directional]

theorem ordered_succ (j : ℕ) (w : Einstein.X) (a : Fin j → Fin 4) (i k l : Fin 4) :
    χ.ordered (j+1) w (Fin.cons l a,i,k) =
      fderiv ℝ (fun z => χ.ordered j z (a,i,k)) w (axis l) := by
  simp only [ordered,WithLp.ofLp_toLp,List.ofFn_succ,Function.comp_apply,Fin.cons_zero,
    Fin.cons_succ,Sobolev.directional]
  rfl

theorem spatial_succ (j : ℕ) (w : Einstein.X) (a : Fin j → Fin 4) (i k : Fin 4) (l : Fin 3) :
    χ.ordered (j+1) w (Fin.cons l.succ a,i,k) =
      spatialPartials (fun z => χ.ordered j z (a,i,k)) w l :=
  χ.ordered_succ j w a i k l.succ

theorem ordered_norm_sq (j : ℕ) (w : Einstein.X) :
    ‖χ.ordered j w‖^2 = ∑ a, ∑ i, ∑ k, (χ.ordered j w (a,i,k))^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

end WaveMap

namespace Collar

variable {p : CollarParameters} {D : MaximalData} (C : Collar p D) (i : C.W)

def G (j : ℕ) := (C.chart i).ordered j
def w (i : C.W) (x : X) := match i with
  | none => Weighted.weight x
  | some _ => 1

variable {ι : Type*} [Fintype ι]

def arrayLp (U : Set X) (q : ℝ≥0∞) (f : X → EuclideanSpace ℝ ι) :=
  eLpNorm f q (volume.restrict U)

def spatialH (U : Weighted.Region) (m : ℕ) (f : X → EuclideanSpace ℝ ι) :=
  Weighted.unweightedNorm U m f

def spatialWeightedH (U : Weighted.Region) (m : ℕ) (δ : ℝ) (f : X → EuclideanSpace ℝ ι) :=
  Weighted.weightedNorm U m δ f

def intersection {E : Type*} (N M : E → ℝ≥0∞) (u : E) := N u + M u

theorem arrayLp_length (U : Set X) (q : ℝ≥0∞) (f : X → EuclideanSpace ℝ ι) :
    arrayLp U q f = eLpNorm (fun x => ‖f x‖) q (volume.restrict U) :=
  (eLpNorm_norm _).symm

theorem spatialH_sq (U : Weighted.Region) (m : ℕ) (f : X → EuclideanSpace ℝ ι) :
    spatialH U m f ^ 2 = ∑ α : Weighted.JetIndex m, ∫⁻ x in (U : Set X),
      ‖Weighted.derivative U α.val f x‖ₑ ^ 2 :=
  (Weighted.unweightedNorm_sq _ _ _).trans (Weighted.unweightedSq_eq_integral _ _ _)

theorem spatialWeightedH_sq (U : Weighted.Region) (m : ℕ) (δ : ℝ)
    (f : X → EuclideanSpace ℝ ι) :
    spatialWeightedH U m δ f ^ 2 = ∑ α : Weighted.JetIndex m, ∫⁻ x in (U : Set X),
      ENNReal.ofReal (Weighted.weight x ^ (2 * Weighted.exponent δ α.val)) *
        ‖Weighted.derivative U α.val f x‖ₑ ^ 2 :=
  (Weighted.weightedNorm_sq _ _ _ _).trans (Weighted.normSq_eq_integral _ _ _ _)

end Collar
end Curvature.WaveAtlas
