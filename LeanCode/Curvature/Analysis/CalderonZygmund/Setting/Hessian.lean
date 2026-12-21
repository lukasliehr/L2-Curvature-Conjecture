import Curvature.Analysis.CalderonZygmund.Setting.Multiplier

/-!
# Cartesian Hessian arrays and compact tests

The entry convention is the ordered real derivative with the first
slot outermost. The nine complex entries carry the Euclidean norm.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

abbrev Hessian := EuclideanSpace ℂ (Fin 3 × Fin 3)

def pack (f : Fin 3 → Fin 3 → X → ℂ) (x : X) : Hessian :=
  WithLp.toLp 2 fun k => f k.1 k.2 x

theorem pack_sq (f : Fin 3 → Fin 3 → X → ℂ) (x : X) :
    ‖pack f x‖^2 = ∑ i, ∑ j, ‖f i j x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (i : Fin 3) (f : X → E) (x : X) := fderiv ℝ f x (axis i)
def laplacian (f : X → E) (x : X) := ∑ i, D i (D i f) x

theorem D_smooth (i : Fin 3) {f : X → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem D_support (i : Fin 3) {f : X → E} (hk : HasCompactSupport f) :
    HasCompactSupport (D i f) := hk.fderiv_apply ℝ _

theorem laplacian_smooth {f : X → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (laplacian f) :=
  ContDiff.sum fun i _ => D_smooth i (D_smooth i hf)

theorem laplacian_support {f : X → E} (hk : HasCompactSupport f) :
    HasCompactSupport (laplacian f) := by
  rw [show laplacian f = ∑ i, D i (D i f) from funext fun _ => (Finset.sum_apply _ _ _).symm]
  rw [Fin.sum_univ_three]
  exact ((D_support _ (D_support _ hk)).add (D_support _ (D_support _ hk))).add
    (D_support _ (D_support _ hk))

theorem hessian_mem (i j : Fin 3) {f : X → E} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    MemLp (D i (D j f)) 2 volume :=
  (D_smooth i (D_smooth j hf)).continuous.memLp_of_hasCompactSupport
    (D_support i (D_support j hk))

theorem laplacian_mem {f : X → E} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    MemLp (laplacian f) 2 volume :=
  (laplacian_smooth hf).continuous.memLp_of_hasCompactSupport (laplacian_support hk)

end

def hessian (f : X → ℂ) := pack (fun i j => D i (D j f))

end Curvature.Elliptic.CZ
