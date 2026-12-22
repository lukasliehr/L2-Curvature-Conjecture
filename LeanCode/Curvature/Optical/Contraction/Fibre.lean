import Curvature.Optical.Contraction.Frame
import Curvature.Bel.Algebra.Polarization

/-!
# The oriented curvature contraction

For `st:fd096-1:curvature-contraction`, the curvature acts on the last
argument of the lowered array. Both signs in the contraction are
negative in the order X,Y. The coordinate-free expressions below work
in each fibre, independently of any smooth extension of the frame.
-/

open Module
noncomputable section

namespace Curvature.Optical.Contraction

open Bel (volume volumeTensor firstPair value)
open Tensor.WeightedContractions (permute)
open Bel.Null (axis Index)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Screen V} {e : Basis Index ℝ s.plane} {o : Orientation ℝ V Slot}
    {F : Tensor V 0 4}

def area (s : Screen V) (o : Orientation ℝ V Slot) : LinearMap.BilinForm ℝ s.plane :=
  (firstPair (permute Bel.flipPairs (volumeTensor s.flat o)) s.T s.N).compl₁₂
    s.plane.subtype s.plane.subtype

theorem area_apply (x y : s.plane) :
    area s o x y = volume s.flat o ![s.T,s.N,x.val,y.val] := by
  change value (permute Bel.flipPairs (volumeTensor s.flat o)) x.val y.val s.T s.N = _
  rw [Bel.value_permute]
  exact Bel.volumeTensor_apply s.flat o _ _ _ _

def curvatureMap (s : Screen V) (o : Orientation ℝ V Slot) (r z : ℝ) :
    LinearMap.BilinForm ℝ s.plane := (-r) • s.gamma - z • area s o

theorem curvatureMap_apply (r z : ℝ) (x y : s.plane) :
    curvatureMap s o r z x y =
      -r * s.gamma x y - z * volume s.flat o ![s.T,s.N,x.val,y.val] := by
  simp only [curvatureMap,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,area_apply]

def mixed (s : Screen V) (F : Tensor V 0 4) : LinearMap.BilinForm ℝ s.plane :=
  (firstPair (permute (Equiv.swap (1 : Slot) 2) F) (s.T + s.N) (s.T - s.N)).compl₁₂
    s.plane.subtype s.plane.subtype

theorem mixed_apply (x y : s.plane) :
    mixed s F x y = value F x.val (s.T + s.N) y.val (s.T - s.N) := by
  change value (permute (Equiv.swap (1 : Slot) 2) F) x.val y.val (s.T + s.N) (s.T - s.N) = _
  rw [Bel.value_permute]
  rfl

def scalar (s : Screen V) (F : Tensor V 0 4) : ℝ :=
  (1/4) * value F (s.T - s.N) (s.T + s.N) (s.T - s.N) (s.T + s.N)

theorem entries (hs : s.Valid) (he : Observer.OrthoFrame s.gamma e)
    (hd : finrank ℝ V = 4) (ho : volume s.flat o ![s.T,s.N,(e 0).val,(e 1).val] = 1)
    (h : Bel.IsWeyl s.flat F) (i j : Index) :
    mixed s F (e i) (e j) =
      curvatureMap s o (scalar s F) (scalar s (Bel.leftDual s.flat o F)) (e i) (e j) := by
  obtain ⟨b,hb,ht,hn,ha⟩ := adapted hs he hd
  have hb' : b.orientation = o := ScreenAlgebra.orientation hb (by rw [ht,hn,ha,ha,ho])
  have hm := (ScreenAlgebra.identities h hb hb').cross j i
  have hε := ScreenAlgebra.epsilon_eq hb hb' i j
  rw [ScreenAlgebra.epsilon_eq hb hb'] at hm
  simp only [ScreenAlgebra.epsilon, Bel.Null.sigma, Bel.Null.rho, Bel.Null.incoming,
    Bel.Null.outgoing,ht,hn,ha] at hm hε
  have hj : Bel.Null.J j i = -Bel.Null.J i j := by
    fin_cases i <;> fin_cases j <;> simp [Bel.Null.J]
  simp only [hj,ScreenAlgebra.delta,eq_comm (a := j) (b := i)] at hm
  rw [mixed_apply,h.exchange,h.first,hm,curvatureMap_apply,hε,he,scalar,scalar]
  ring

theorem contraction (hs : s.Valid) (he : Observer.OrthoFrame s.gamma e)
    (hd : finrank ℝ V = 4) (ho : volume s.flat o ![s.T,s.N,(e 0).val,(e 1).val] = 1)
    (h : Bel.IsWeyl s.flat F) (x y : s.plane) :
    value F x.val (s.T + s.N) y.val (s.T - s.N) =
      curvatureMap s o (scalar s F) (scalar s (Bel.leftDual s.flat o F)) x y ∧
    value F x.val (s.T + s.N) y.val (s.T + s.N) =
      value F (s.T + s.N) x.val (s.T + s.N) y.val := by
  have hm : mixed s F = curvatureMap s o (scalar s F) (scalar s (Bel.leftDual s.flat o F)) :=
    e.ext fun i => e.ext fun j => entries hs he hd ho h i j
  constructor
  · rw [← mixed_apply,hm]
  · rw [h.first,h.second,neg_neg]

end Curvature.Optical.Contraction
