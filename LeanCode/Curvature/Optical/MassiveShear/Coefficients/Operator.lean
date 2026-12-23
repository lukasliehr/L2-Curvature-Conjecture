import Curvature.Optical.Hodge.Operators.Contraction
import Curvature.Optical.Massive.Blocks.Extra
import Curvature.Optical.Massive.Blocks.Plane
import Curvature.Optical.MassiveShear.Coefficients.Label
import Curvature.Optical.MassiveShear.Coefficients.Screen

/-!
# The coefficients of the block operator in the optical chart

For `st:fd116-1:coefficients`. For a block `D` the expression of `D+i` in the coordinates `y` and
the frame `E` is `A_i∂_{y^i}+B`. Here `A_i` is the symbol of the block at the row `(G_{ia})_a` and
`B` consists of the rotation coefficients and `i`. The source is `f = (0,2^{-1/2}(d_Pτ)_E)`.
-/

open Filter Set Module
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open Einstein (Mat)
open Massive (W₂)
open Sharp (X)
open Sobolev (axis Gradient)

/-- The rows of a matrix as plane vectors. -/
def rowL (i : Fin 2) : Mat 2 →L[ℝ] X := LinearMap.toContinuousLinearMap
  { toFun := fun M => WithLp.toLp 2 fun a => M i a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem rowL_one (i : Fin 2) : rowL i 1 = axis i := by
  refine PiLp.ext fun a => ?_
  change (1 : Mat 2) i a = axis i a
  rw [Matrix.one_apply]
  fin_cases i <;> fin_cases a <;> simp [axis]

section Blocks

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] (D : Massive.Block W)

/-- The symbol of a block as a linear function of the covector. -/
def symbolL : X →L[ℝ] W →L[ℂ] W := LinearMap.toContinuousLinearMap
  { toFun := fun ξ => D.symbol ξ
    map_add' := fun ξ η => ContinuousLinearMap.ext fun w => by
      change D.A (Massive.Block.insert (ξ+η) w) = D.A _ + D.A _
      rw [← map_add]
      exact congrArg _ (PiLp.ext fun i => add_smul (ξ i) (η i) w)
    map_smul' := fun c ξ => ContinuousLinearMap.ext fun w => by
      change D.A (Massive.Block.insert (c • ξ) w) = c • D.A _
      rw [← D.A.map_smul_of_tower]
      exact congrArg _ (PiLp.ext fun i => mul_smul c (ξ i) w) }

theorem symbolL_apply (ξ : X) (w : W) : symbolL D ξ w = D.A (WithLp.toLp 2 fun i => ξ i • w) := rfl

/-- The Euclidean coefficient `A_i⁰`. -/
def flatA (i : Fin 2) : W →L[ℂ] W := symbolL D (axis i)

variable (W) in
/-- The Euclidean coefficient `B⁰ = iI`. -/
def flatB : W →L[ℂ] W := Complex.I • ContinuousLinearMap.id ℂ W

/-- A gradient is the sum of its insertions. -/
theorem block_axis (g : Fin 2 → W) :
    D.A (WithLp.toLp 2 g) = ∑ i, flatA D i (g i) := by
  simp only [flatA,symbolL_apply]
  rw [← map_sum]
  refine congrArg _ (PiLp.ext fun j => ?_)
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  fin_cases j <;> simp [axis]

theorem symbol_axis (ξ : X) (w : W) : symbolL D ξ w = ∑ i, ξ i • flatA D i w := by
  rw [symbolL_apply,block_axis]
  exact Finset.sum_congr rfl fun i _ => (flatA D i).map_smul_of_tower (ξ i) w

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The coefficient `A_i`. -/
def coeffA (i : Fin 2) (z : ℝ × Space × X) : W →L[ℂ] W := symbolL D (rowL i (G.rootA P z))

/-- The coefficient `B`. -/
def coeffB (z : ℝ × Space × X) : W →L[ℂ] W :=
  ∑ i, G.spinA P i z • (flatA D i).comp D.S + flatB W

variable {G} (h : G.Exterior) (hc : G.Coordinates)
include h hc

/-- `A_i-A_i⁰` has order `1/2`. -/
theorem Exterior.coeffA_sub (i : Fin 2) :
    Symbol (G.box P.toWindow) (1/2) fun z => G.coeffA D P i z - flatA D i :=
  (((h.rootA_sub P hc).post (rowL i)).post (symbolL D)).congr fun z _ => by
    have h₁ := (rowL i).map_sub (G.rootA P z) 1
    have h₃ := (symbolL D).map_sub (rowL i (G.rootA P z)) (axis i)
    rw [rowL_one] at h₁
    rw [← h₁] at h₃
    exact h₃.symm

/-- `B-B⁰` has order `3/2`. -/
theorem Exterior.coeffB_sub :
    Symbol (G.box P.toWindow) (3/2) fun z => G.coeffB D P z - flatB W :=
  (Symbol.sum Finset.univ fun i _ => ((h.spinA P hc i).smul
    (Symbol.constant ((flatA D i).comp D.S))).cast (s' := 3/2) (by norm_num)).congr
      fun z _ => add_sub_cancel_right _ _

end Geometry
end Blocks

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The expansion source `f = (0,2^{-1/2}(d_Pτ)_E)`. -/
def sourceA (z : ℝ × Space × X) : W₂ :=
  WithLp.toLp 2 (0,WithLp.toLp 2 fun a => (((√2)⁻¹ * G.dtauA P a z : ℝ) : ℂ))

variable {G}

/-- The source has order `5/2`. -/
theorem Exterior.sourceA (h : G.Exterior) (hc : G.Coordinates) :
    Symbol (G.box P.toWindow) (5/2) (G.sourceA P) := by
  let c (a : Fin 2) : W₂ :=
    WithLp.toLp 2 (0,WithLp.toLp 2 fun b => if a = b then (((√2)⁻¹ : ℝ) : ℂ) else 0)
  refine (Symbol.sum Finset.univ fun a _ => ((h.dtauA P hc a).smul
    (Symbol.constant (c a))).cast (s' := 5/2) (by norm_num)).congr fun z _ => ?_
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun b => ?_))
  · simp [Geometry.sourceA,c]
  · fin_cases b <;> simp [Geometry.sourceA,c,Fin.sum_univ_two,mul_comm]

end Geometry
end Curvature.Optical.MassiveShear
