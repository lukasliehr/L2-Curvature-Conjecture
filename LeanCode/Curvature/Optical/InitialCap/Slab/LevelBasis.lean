import Curvature.Optical.InitialCap.Slab.CapIdentify

/-!
# Two horizontal bases for one level and the area of a transported graph

For Definition `st:fm115-2:assembly-input`. A level of the glued seed is a graph over every ordered
orthonormal basis of the plane orthogonal to the direction. If the bases are E and `E' = EO` with O
orthogonal, then `E'y' = E(Oy')`, so the height f in the first coordinates becomes `y' ↦ f(Oy')` in
the second. At size zero the height is the level v. The area of the section `{U₀ = v}` is
`√det γ₀ dy` in the labels of the transported graph, whose initial density is the same function.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere Space)
open Annulus (Parameters)
open Inversion (Seed flat)
open Parabolic.Graph (Ambient Plane)
open StripSelection (Frame)
open Sharp (X)

set_option synthInstance.maxSize 3072

namespace Section
variable {u : Seed} {w : Sphere} {v : ℝ} (S T : Section u w v)

/-- With the horizontal bases E of S and E' of T the isometry `O = EᵀE'` satisfies
`E'y' = E(Oy')`. -/
theorem turn_base (y : Plane) : ∑ i, y i • T.e i = ∑ i, T.turn S y i • S.e i := by
  have h (R : Section u w v) (z : Plane) : ∑ i, z i • R.e i = (R.L z).val :=
    add_right_cancel ((R.X_apply z).symm.trans (R.X_eq z))
  rw [h T,h S,turn]
  exact congrArg Subtype.val (S.L.apply_symm_apply (T.L y)).symm

theorem inner_direction (y : Plane) : ⟪S.X y,w.val⟫ = S.f y := by
  rw [S.X_eq,inner_add_left,real_inner_smul_left,real_inner_comm,plane_inner,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one,zero_add]

/-- The height f in the coordinates of E becomes `y' ↦ f(Oy')` in those of E', and the labels of a
point are unique in each basis. -/
theorem turn_height (y : Plane) : T.X y = S.X (T.turn S y) ∧ T.f y = S.f (T.turn S y) ∧
    ∀ z, T.X y = S.X z → z = T.turn S y := by
  have h := T.X_turn S y
  refine ⟨h,by rw [← T.inner_direction,h,S.inner_direction],fun z hz => ?_⟩
  have hh (R : Section u w v) (a : Plane) : (R.L a).val = R.X a - ⟪R.X a,w.val⟫ • w.val := by
    rw [R.inner_direction,R.X_eq,add_sub_cancel_right]
  have h₁ : S.L z = S.L (T.turn S y) := Subtype.ext (by rw [hh S,hh S,← hz,← h])
  exact S.L.injective h₁

/-- For the affine phase the height is the level. -/
theorem flat_height {v : ℝ} (S : Section flat w v) (y : Plane) : S.f y = v :=
  (S.inner_direction y).symm.trans (S.X_level y)

end Section

namespace CommonCap

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {P : CommonChoices p} {S h η : ℝ} (D : CommonCap P S h η)

local notation "U₀" => P.seed.U D.buffer.cap D.buffer.cap_size Frame.standard

/-- At size zero the height of every level of the glued seed is its value v. -/
theorem level_height (hz : D.capSizeValue = 0) {w : Sphere} {v : ℝ} (T : Section U₀ w v)
    (y : X) : T.f y = v := by
  have h : T.X y ∈ {x | U₀ (x,w) = v} := T.X_level y
  rw [mem_setOf_eq,(D.affine hz _).2.2 w,T.inner_direction] at h
  exact h

/-- The initial density of a transported graph is `√det γ₀` for the metric `γ₀ = X_v^*g(0)` of the
section, and the area `dA₀` of the section is its image of `√det γ₀ dy`. -/
theorem level_area (σ : NormalData.Sign) (w : Sphere) (z : ℝ)
    (T : Section U₀ (seedAngle σ w) (-z)) (he : ∀ i, T.e i = (D.graph.branch σ w).axes.a i) :
    (∀ y, ((D.graph.branch σ w).geometry z).J (0,y) = T.J D.buffer.cap.h y) ∧
      T.area D.buffer.cap.h = Measure.map (fun y => (D.graph.branch σ w).x (0,z,y))
        ((volume : Measure X).withDensity fun y =>
          ENNReal.ofReal (((D.graph.branch σ w).geometry z).J (0,y))) := by
  have hX : T.X = fun y => (D.graph.branch σ w).x (0,z,y) :=
    funext fun y => (D.level_unique σ w T he y).1
  have hm := (D.start σ w).plane T fun y => (D.level_unique σ w T he y).1
  have hJ (y : X) : ((D.graph.branch σ w).geometry z).J (0,y) = T.J D.buffer.cap.h y := by
    have h₁ : ((D.graph.branch σ w).geometry z).J (0,y) = ((D.graph.branch σ w).P₀ z).ρ y := by
      rw [Hodge.Geometry.J,Hodge.Geometry.gram,Heat.Plane.Comparable.ρ]
      exact congrArg (fun m => √(Matrix.det m)) (((D.graph.branch σ w).P₀ z).gram_eq y)
    rw [h₁,Section.J]
    exact congrArg (fun m => √(Matrix.det m)) (hm y)
  refine ⟨hJ,?_⟩
  rw [← hX,funext fun y => congrArg ENNReal.ofReal (hJ y)]
  rfl

end CommonCap
end Curvature.Optical.InitialCap
