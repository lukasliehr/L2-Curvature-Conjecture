import Curvature.Parabolic.SmoothGraph.Spatial.Line
import Curvature.Parabolic.Composition.Jet
import Curvature.Parabolic.Conventions.Product

/-!
# Displacement derivatives of a translated graph

In `sc:parabolic:geometric-reduction`, the identity for continuous
representatives holds at every time. The first and second arrays
can therefore be identified with the spatial jet and Hessian in
order four whenever representatives of orders five and six are
available. No temporal continuity of the order-six lift is needed.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.SmoothGraph.Spatial
open Sobolev (Domain Hs axis)
local notation "X" => Domain 2
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ : Set E} {T : ℝ} {U : E × X → C(Icc 0 T,H 4)} {p : E × X}

theorem Orbit.dh_value (hu : Orbit Λ U) (ho : IsOpen Λ)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) (x : X) (i : Fin 2) :
    rep (dh i U p t) x = fderiv ℝ (rep (U p t)) x (axis i) := by
  rw [← realLower_value (by norm_num) (by norm_num : (2:ℝ) ≤ 4) (dh i U p t),
    hu.lower_dh ho i hp,Translation.derivative_value (by norm_num)]

theorem Orbit.d2h_value (hu : Orbit Λ U) (ho : IsOpen Λ)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) (x : X) (i j : Fin 2) :
    rep (dh i (dh j U) p t) x =
      fderiv ℝ (fderiv ℝ (rep (U p t))) x (axis i) (axis j) := by
  have he : rep (dh j U p t) = fun y => fderiv ℝ (rep (U p t)) y (axis j) :=
    funext fun y => hu.dh_value ho hp t y j
  rw [(hu.differentiate ho j).dh_value ho hp,he]
  have hc := Hs.realRepresentative_contDiff (k := 2) (by norm_num) (U p t)
  exact (GeometryBackground.mixed_second (by simpa using hc.contDiffAt (x := x))
    (axis i) (axis j)).1

theorem Orbit.jet_eq (hu : Orbit Λ U) (ho : IsOpen Λ)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) {u : H 5}
    (hu' : realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ u = U p t) :
    assemble 4 2 (Fin 3) (Fin.cons (U p t) (fun i => dh i U p t)) =
      jetOf (by norm_num : (4:ℝ)+1 ≤ 5) u := by
  apply disassemble_injective 4 2 (Fin 3)
  funext k
  apply Product.ext
  intro x
  rw [disassemble_value (by norm_num),assemble_value (by norm_num),
    disassemble_value (by norm_num)]
  have he : rep (U p t) = rep u := by rw [← hu',realLower_value (by norm_num)]
  have hj := jetOf_value (by norm_num : (1:ℝ) < 4) (by norm_num : (4:ℝ)+1 ≤ 5) u x
  cases k using Fin.cases with
  | zero => rw [Fin.cons_zero,hj.1,he]
  | succ i => rw [Fin.cons_succ,hj.2,hu.dh_value ho hp,he]

theorem Orbit.hessian_eq (hu : Orbit Λ U) (ho : IsOpen Λ)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) {u : H 6}
    (hu' : realLower (by norm_num : (4:ℝ) ≤ 6) 2 ℝ u = U p t) :
    assemble 4 2 (Fin 2 × Fin 2) (fun ij => dh ij.1 (dh ij.2 U) p t) =
      D2Of (by norm_num : (4:ℝ)+2 ≤ 6) u := by
  apply disassemble_injective 4 2 (Fin 2 × Fin 2)
  funext ⟨i,j⟩
  apply Product.ext
  intro x
  have he : rep (U p t) = rep u := by rw [← hu',realLower_value (by norm_num)]
  rw [disassemble_value (by norm_num),assemble_value (by norm_num),
    disassemble_value (by norm_num),D2Of_value (by norm_num),hu.d2h_value ho hp,he]

end Curvature.Parabolic.SmoothGraph.Spatial
