import Curvature.Optical.Massive.Correction.Bilinear.Basic
import Curvature.Optical.Massive.Correction.Increment.Lists

/-!
# The mixed error in the transported lists

The signed rotation of the source is the sum of the two fixed
bilinear terms. The lapse multiplies exactly the three terms
coming from the derivative of the coefficients.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Bilinear

open Sharp (X)
open Sobolev (Gradient)
open CutTrace (Base first second source)
open Increment (zeta residual covariant rates values)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M)

theorem read_zeta (z : Base) : read (H.list H.zeta z) = zeta H z :=
  PiLp.ext (read_list H H.zeta z)

def kappa (z : Base) : X := read (H.list H.kappaBar z)

theorem kappa_apply (z : Base) (i : Fin 2) : kappa H z i = first H H.kappaBar i z :=
  read_list H H.kappaBar z i

theorem K_entry (z : Base) (i j : Fin 2) :
    Commutator.K H i j z = H.n z * H.list H.χ z ![i,j] := by
  rw [second_list]
  exact SectionCurl.K_apply _ _ _ _

def sourceList (z : Base) : X := WithLp.toLp 2 fun i => source H i z

theorem source_eq (z : Base) :
    sourceList H z =
      act ℝ (H.list H.χ z) (zeta H z) + trace (H.list H.χ z) • kappa H z := by
  refine PiLp.ext fun i => ?_
  change source H i z = _
  rw [PiLp.add_apply,act_apply,PiLp.smul_apply,kappa_apply,trace_apply]
  simp only [source,Finset.sum_add_distrib,second_list,smul_eq_mul,Finset.sum_mul]
  rfl

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (D : Block W)

attribute [local instance] InnerProductSpace.complexToReal

theorem twist_zeta (z : Base) (v : W) :
    twistList D (H.list H.zeta z) v = twist D (zeta H z) v := by
  rw [twistList_apply,read_zeta,twist_apply]

theorem source_twist (z : Base) (v : W) :
    twist D (sourceList H z) v =
      T₁ D (H.list H.χ z) (Block.insert (zeta H z) v) +
      T₂ D (H.list H.χ z) (Block.insert (kappa H z) v) := by
  rw [source_eq,map_add,map_smul,add_apply,smul_apply,twist_apply,twist_apply,
    T₁_insert,T₂_insert]

theorem residual_eq (z : Base) (v : W) (i : Fin 2) :
    residual H i z • D.S v = (H.n z • twist D (sourceList H z) v) i := by
  rw [PiLp.smul_apply,twist_apply,b_apply,← mul_smul]
  apply congrArg (· • D.S v)
  fin_cases i <;> simp [Increment.residual,sourceList]

theorem values_eq (w : W) (p : Gradient 2 W) (z : Base) :
    values H D w p z = Increment.rows H D w p z - twist D (zeta H z) w := by
  refine PiLp.ext fun i => ?_
  rw [PiLp.sub_apply,twist_apply,b_apply]
  change Increment.corrected H D i w p z = covariant H D i w p z - _
  rw [Increment.corrected,Increment.remainder,sub_smul,covariant,add_sub_assoc]

def mixed (A : Two) (G Z₁ Z₂ : Gradient 2 W) :=
  -(act W A G) + T₁ D A Z₁ + T₂ D A Z₂

def error (n : ℝ) (A : Two) (G Z₁ Z₂ : Gradient 2 W) (ζ : X) (Ξ : W) :=
  n • mixed D A G Z₁ Z₂ - twist D ζ Ξ

theorem rates_eq (w : W) (p : Gradient 2 W) (z : Base) :
    rates H D w p z = H.n z • mixed D (H.list H.χ z) (Increment.rows H D w p z)
      (Block.insert (zeta H z) w) (Block.insert (kappa H z) w) := by
  rw [mixed,add_assoc,← source_twist,smul_add,smul_neg]
  refine PiLp.ext fun i => ?_
  change Increment.rate H D i w p z = _
  simp only [Increment.rate,residual_eq,PiLp.add_apply,PiLp.neg_apply,PiLp.smul_apply,
    act_apply,Finset.smul_sum,K_entry,mul_smul]
  rfl

theorem error_eq (w : W) (p : Gradient 2 W) (Ξ : W) (z : Base) :
    rates H D w p z - b D (zeta H z) Ξ =
      error D (H.n z) (H.list H.χ z) (Increment.rows H D w p z)
        (Block.insert (zeta H z) w) (Block.insert (kappa H z) w) (zeta H z) Ξ := by
  rw [rates_eq,error,twist_apply]

theorem derivative_eq (w : W) (p : Gradient 2 W) (Ξ : W) (q : Gradient 2 W) (z : Base) :
    values H D Ξ q z + rates H D w p z =
      Increment.rows H D Ξ q z + error D (H.n z) (H.list H.χ z)
        (Increment.rows H D w p z) (Block.insert (zeta H z) w)
        (Block.insert (kappa H z) w) (zeta H z) Ξ := by
  rw [values_eq,twist_apply,← error_eq]
  abel

theorem derivative_lists (w : W) (p : Gradient 2 W) (Ξ : W) (q : Gradient 2 W) (z : Base) :
    values H D Ξ q z + rates H D w p z = Increment.rows H D Ξ q z +
      (H.n z • mixed D (H.list H.χ z) (Increment.rows H D w p z)
        (Block.insert (read (H.list H.zeta z)) w)
        (Block.insert (read (H.list H.kappaBar z)) w) - twistList D (H.list H.zeta z) Ξ) := by
  rw [derivative_eq,error,read_zeta,twist_zeta]
  rfl

end Curvature.Optical.Massive.Correction.Bilinear
