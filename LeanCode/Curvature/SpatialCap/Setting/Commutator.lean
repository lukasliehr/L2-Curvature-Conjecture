import Curvature.SpatialCap.Setting.Connection

/-!
# The time–space commutator on the closed cylinder

Definition 128.1 (`st:spatial-cap:setting`), (C2). The vector bracket
and its action on functions use the derivative on the allowed side.
The closure of the open cylinder includes both time faces, so
mixed partials commute at those points as well.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSpace ChartSmooth)
open Harmonic (X)
open ScalarRegion (column areaWeight timeAxis)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)

namespace Cylinder

variable {p : Parameters} (C : Cylinder p) {z : ChartPoint}

theorem bracket (hz : z ∈ p.K) (i : Fin 3) :
    VectorField.lieBracketWithin ℝ C.T (C.e i.succ) p.K z =
      C.a i z • C.T z + ∑ j : Fin 3, (C.k i j z + C.q j i z) • C.e j.succ z := by
  rw [T,← C.torsion hz,C.derivative_frame,C.derivative_frame,
    Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun l => C.A i.succ z l 0 • C.e l z),
    (C.normal_entry hz i.succ i).2,zero_smul,zero_add,add_sub_assoc,← Finset.sum_sub_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [(C.normal_entry hz i.succ j).1,← sub_smul,k,q,neg_add_eq_sub]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def along (i : Fin 4) (f : ChartPoint → E) (z : ChartPoint) :=
  fderivWithin ℝ f p.K z (C.e i z)

abbrev dt := C.along (E := E) 0
abbrev d (i : Fin 3) := C.along (E := E) i.succ

def word : (n : ℕ) → (Fin n → Fin 3) → (ChartPoint → E) → ChartPoint → E
  | 0,_,f => f
  | n+1,I,f => C.d (I 0) (word n (Fin.tail I) f)

def ordered (n : ℕ) (f : ChartPoint → E) (z : ChartPoint) (I : Fin n → Fin 3) :=
  C.word n I f z

theorem word_zero (f : ChartPoint → E) (I : Fin 0 → Fin 3) : C.word 0 I f = f := rfl

theorem commutator (hz : z ∈ p.K) {f : ChartPoint → E} (hf : ContDiffOn ℝ 2 f p.K)
    (i : Fin 3) :
    C.dt (C.d i f) z - C.d i (C.dt f) z =
      C.a i z • C.dt f z + ∑ j : Fin 3, (C.k i j z + C.q j i z) • C.d j f z := by
  have hh : z ∈ closure (interior p.K) := by
    rw [Parameters.K,times,interior_prod_eq,closure_prod_eq,
      closure_interior_Icc (by norm_num : (-1:ℝ) ≠ 0),isOpen_ball.interior_eq]
    exact ⟨hz.1,subset_closure hz.2⟩
  have hd (j) : DifferentiableWithinAt ℝ (C.e j) p.K z :=
    (C.smooth j).smoothOn.differentiableOn (by simp) _ hz
  have he := VectorField.fderivWithin_apply_lieBracket (hf z hz) (by simp)
    p.unique hh hz (hd i.succ) (hd 0)
  rw [show C.e 0 = C.T from rfl,C.bracket hz,map_add,map_smul,map_sum] at he
  simp only [map_smul] at he
  exact he.symm

end Cylinder
end Curvature.SpatialCap
