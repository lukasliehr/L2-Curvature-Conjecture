import Curvature.Sharp.Interface
import Curvature.Sharp.SquareSum
import Curvature.Heat.Resolutions

/-!
# Real tensor multipliers on the area pivot

The section space of the Levi-Civita tensor calculus and the
area-weighted frame lists are isometric. Conjugate only by this
isometry for the geometric blocks. Passing to unweighted space uses
the separate component map `read`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Bands
open Frame (Leaf)
open Heat.Parameter (Lists)
open Heat (Profiles)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {K : ℝ} (L : Leaf K)

def iso (r : ℕ) : L.Pivot r ≃ₗᵢ[ℝ] ((L.bundle r).realForm L.P).ambient.fixed :=
  L.realIso r

def op (r : ℕ) : Heat.Symbol →ₐ[ℝ] (L.Pivot r →L[ℝ] L.Pivot r) :=
  (iso L r).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom.comp
    ((L.bundle r).realForm L.P).op

variable {r : ℕ}

theorem op_apply (g : Heat.Symbol) (u : L.Pivot r) :
    op L r g u = (iso L r).symm (((L.bundle r).realForm L.P).op g (iso L r u)) := rfl

theorem op_norm (g : Heat.Symbol) (u : L.Pivot r) :
    ‖op L r g u‖ = ‖((L.bundle r).realForm L.P).op g (iso L r u)‖ :=
  (iso L r).symm.norm_map _

theorem read_op_symm (g : Heat.Symbol) (x : Lists r) :
    L.read r (op L r g ((L.read r).symm x)) = Heat.Parameter.op L r g x := rfl

theorem read_op (g : Heat.Symbol) (u : L.Pivot r) :
    L.read r (op L r g u) = Heat.Parameter.op L r g (L.read r u) := by
  rw [← read_op_symm,ContinuousLinearEquiv.symm_apply_apply]

theorem norm_op_symm (g : Heat.Symbol) (x : Lists r) :
    ‖op L r g ((L.read r).symm x)‖ =
      ‖((L.bundle r).realForm L.P).op g ((Heat.Parameter.S L r).symm x)‖ :=
  op_norm L g _

def fourier (C : Cutoff) (j : ℕ) (u : L.Pivot r) : Lists r := realProject C j (L.read r u)

def heat (p : Profiles) (j : ℕ) (u : L.Pivot r) : L.Pivot r := p.H (op L r) j u

def spectral (C : Cutoff) (j : ℕ) (u : L.Pivot r) : L.Pivot r := C.project (op L r) j u

theorem heat_eq (p : Profiles) (j : ℕ) (u : L.Pivot r) : heat L p j u = op L r (p.h j) u := rfl

theorem spectral_eq (C : Cutoff) (j : ℕ) (u : L.Pivot r) :
    spectral L C j u = op L r (C.band j) u := rfl

def a (p : Profiles) (u : L.Pivot r) (j : ℕ) := ‖heat L p j u‖ₑ
def b (C : Cutoff) (u : L.Pivot r) (j : ℕ) := ‖spectral L C j u‖ₑ
def d (C : Cutoff) (u : L.Pivot r) (j : ℕ) := ‖fourier L C j u‖ₑ

end Curvature.Sharp.Bands
