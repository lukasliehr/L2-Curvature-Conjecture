import Curvature.Optical.Bootstrap.Prefix.Root
import Curvature.Optical.CutTrace.Setting
import Curvature.Optical.Massive.Setting.Basic

/-!
# The three input rows on a sharp cap

For both durations in `st:fd112-2:prefix`, take the interpolation
norm on the actual metric graph. The heat operators use the same
geometry and the prescribed profile. Their outputs can be read in
the coordinate or area pivot without any derivative estimate on the
given moving frame.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Sharp.Frame (Leaf)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Heat.Parameter (Lists)
open Sobolev (classicalGradient)

variable {K₀ : ℝ} (P : Comparable K₀) {q : ℕ}

namespace Root

def plane : Massive.Plane where
  g := P.g
  smooth := P.smooth
  metric := P.riemannian
  e := frame P
  regular := smooth P
  ortho := ortho P
  oriented := determinant P

def leaf : Leaf K₀ ⊤ := Heat.Parameter.unrestricted P (frame P) (smooth P) (ortho P)

def initial := CutTrace.listSize (1/2) (fun i y => (plane P).Γ y i)

def coordinate :=
  (plane P).deviation + eLpNorm (classicalGradient P.matrix) 2 volume +
    eLpNorm (classicalGradient (plane P).frame) 2 volume + initial P

end Root

abbrev Field (q : ℕ) := X → Tensor X 0 q
def scalar (f : X → ℝ) : Field 0 := fun x => (Tensor.scalarEquiv X).symm (f x)

namespace Blocks

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 700000

variable (p : Profiles) {M : ℝ≥0∞} (L : Leaf K₀ M)

def output (v : Lists q) (j : ℕ) := Heat.Parameter.op L q (p.h j) v

def dy (v : Lists q) := ∑' j, ‖output p L v j‖ₑ
def area (v : Lists q) := ∑' j, ‖(L.read q).symm (output p L v j)‖ₑ

theorem dy_le (v : Lists q) : dy p L v ≤ ENNReal.ofReal (√K₀) * area p L v := by
  rw [dy,area,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    L.read_bound q ((L.read q).symm (output p L v j))

theorem area_le (v : Lists q) : area p L v ≤ ENNReal.ofReal (√K₀) * dy p L v := by
  rw [area,dy,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (L.unread_bound q _)

open scoped Classical in
def size (N : Lists (0+q) → ℝ≥0∞) (F : Field q) : ℝ≥0∞ :=
  if h : MemLp (L.list F) 2 L.P.μ then N (L.read (0+q) (h.toLp _)) else ⊤

def coordinate (F : Field q) := size L (dy p L) F
def intrinsic (F : Field q) := size L (area p L) F

theorem comparison (F : Field q) :
    coordinate p L F ≤ ENNReal.ofReal (√K₀) * intrinsic p L F ∧
    intrinsic p L F ≤ ENNReal.ofReal (√K₀) * coordinate p L F := by
  unfold coordinate intrinsic size
  split
  · exact ⟨dy_le p L _,area_le p L _⟩
  · simp [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr L.P.pos)).ne']

end Blocks

/-- All functions are in the graph labels. The tensor norms use the
full component lists, including both off-diagonal entries. -/
structure CapFields where
  χ : Field 2
  kP : Field 2
  kappa : Field 1
  kappaBar : Field 1
  zeta : Field 1
  defect : X → ℝ
  db : Field 1
  n : X → ℝ
  w : Field 1
  mass : X → ℝ

namespace CapFields

variable (F : CapFields) (p : Profiles)

def half (G : Field q) := Planar.fractional (Root.leaf P) (1/2) G

def sobolev := half P F.χ + half P F.kP + half P F.kappa + half P F.kappaBar +
    half P F.zeta + half P (scalar F.defect) + half P F.db +
    CutTrace.size (1/2) (fun x => F.n x * F.defect x)

def besov := Blocks.coordinate p (Root.leaf P) F.w +
  Blocks.coordinate p (Root.leaf P) (scalar F.mass)

def area := Blocks.intrinsic p (Root.leaf P) F.w +
  Blocks.intrinsic p (Root.leaf P) (scalar F.mass)

theorem comparison :
    besov P F p ≤ ENNReal.ofReal (√K₀) * area P F p ∧
    area P F p ≤ ENNReal.ofReal (√K₀) * besov P F p := by
  have hw := Blocks.comparison p (Root.leaf P) F.w
  have hμ := Blocks.comparison p (Root.leaf P) (scalar F.mass)
  rw [besov,area,mul_add,mul_add]
  exact ⟨add_le_add hw.1 hμ.1,add_le_add hw.2 hμ.2⟩

structure Bounds (η : ℝ) : Prop where
  coordinate : Root.coordinate P ≤ ENNReal.ofReal (K₀*η)
  half : sobolev P F ≤ ENNReal.ofReal (K₀*η)
  blocks : besov P F p ≤ ENNReal.ofReal (K₀*η)

theorem Bounds.area_bound {η : ℝ} (h : Bounds P F p η) :
    area P F p ≤ ENNReal.ofReal (√K₀ * (K₀*η)) :=
  (comparison P F p).2.trans ((mul_le_mul_right h.blocks _).trans_eq
    (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm)

end CapFields
end Curvature.Optical.Bootstrap
