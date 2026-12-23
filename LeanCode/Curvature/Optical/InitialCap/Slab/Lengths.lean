import Curvature.Optical.InitialCap.Slab.Reflected

/-!
# Lengths and levels of the reflected slice

For Theorem `st:a19-angular-cap:traces`. The Hilbert lengths of the angular defects are the same in
every round frame. At `ω` the reflected slice has the lengths of the original slice at `-ω`, and its
level `v` is the original level `-v` with the same graph parametrization and physical area.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

namespace Slice
variable (C : Slice) (w : Sphere) (x : Ambient)

theorem phys_length (v : Ambient) : (C.phys w).length x v ^ 2 = form (C.g x) v v :=
  ForcedStrip.LapseMultipliers.length_sq (C.metric.positive x) v

theorem length_neg (v : Ambient) : (C.phys w).length x (-v) = (C.phys w).length x v := by
  change √(form (C.g x) (-v) (-v)) = √(form (C.g x) v v)
  rw [map_neg (form (C.g x)),_root_.neg_apply,map_neg,neg_neg]

/-- The Hilbert length of the projected round Hessian in any round frame. -/
theorem angularLength_basis (b : OrthonormalBasis (Fin 2) ℝ (planeAt w)) :
    C.angularLength w x =
      √(∑ i, ∑ j, (C.phys w).length x (C.angularDefect w x (b i) (b j)) ^ 2) := by
  refine congrArg Real.sqrt ?_
  simp_rw [phys_length]
  obtain ⟨h₁,h₂,-⟩ := angle_linear (fun z => C.N z x) w
  exact form_basis₂ (form (C.g x)).toBilinForm (frame w) b (M := C.angularDefect w x)
    (fun f => ((C.proj w x).toLinearMap ∘ₗ (h₁ f).mk').isLinear)
    fun e => ((C.proj w x).toLinearMap ∘ₗ (h₂ e).mk').isLinear

/-- The Hilbert length of the Gram defect in any round frame. -/
theorem gramLength_basis (b : OrthonormalBasis (Fin 2) ℝ (planeAt w)) :
    C.gramLength w x = √(∑ i, ∑ j, C.gramDefect w x (b i) (b j) ^ 2) := by
  refine congrArg Real.sqrt ?_
  let L : planeAt w →ₗ[ℝ] Ambient := (angle_linear (fun z => C.N z x) w).2.2.mk'
  let G : LinearMap.BilinForm ℝ (planeAt w) :=
    (form (C.g x)).toBilinForm.compl₁₂ L L - innerₗ (planeAt w)
  have hs := form_basis₂ (LinearMap.mul ℝ ℝ) (frame w) b (M := fun e f => G e f)
    (fun f => (G.flip f).isLinear) fun e => (G e).isLinear
  have h (c : OrthonormalBasis (Fin 2) ℝ (planeAt w)) :
      ∑ i, ∑ j, C.gramDefect w x (c i) (c j) ^ 2 =
        ∑ i, ∑ j, LinearMap.mul ℝ ℝ (G (c i) (c j)) (G (c i) (c j)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  exact (h _).trans (hs.trans (h _).symm)

/-- The tangential gradient of a component of `d_ω b₀`, as a function of the direction. -/
def lapseGradient (e : planeAt w) : Ambient :=
  C.proj w x ((C.phys w).grad (fun y => delta C.b w y e) x)

theorem lapseGradient_linear (r : Bounds.Regular C.g C.u) :
    IsLinearMap ℝ (C.lapseGradient w x) := by
  have hd (e : planeAt w) : DifferentiableAt ℝ (fun y => delta C.b w y e) x :=
    (delta_smooth (bridge_smooth C r).1 w e).differentiable (by simp) x
  have hl (y : Ambient) := (angle_linear (fun z => C.b z y) w).2.2
  constructor
  · intro a b
    have h : (fun y => delta C.b w y (a + b)) = fun y => delta C.b w y a + delta C.b w y b :=
      funext fun y => (hl y).map_add a b
    change C.proj w x ((field C.g x).inverse (fderiv ℝ (fun y => delta C.b w y (a + b)) x)) = _
    rw [h,fderiv_fun_add (hd a) (hd b),map_add,map_add]
    rfl
  · intro t a
    have h : (fun y => delta C.b w y (t • a)) = fun y => t • delta C.b w y a :=
      funext fun y => (hl y).map_smul t a
    change C.proj w x ((field C.g x).inverse (fderiv ℝ (fun y => delta C.b w y (t • a)) x)) = _
    rw [h,fderiv_fun_const_smul (hd a),map_smul,map_smul]
    rfl

/-- The Hilbert length of the tangential derivative of `d_ω b₀` in any round frame. -/
theorem lapseLength_basis (r : Bounds.Regular C.g C.u)
    (b : OrthonormalBasis (Fin 2) ℝ (planeAt w)) :
    C.lapseLength w x = √(∑ i, (C.phys w).length x (C.lapseGradient w x (b i)) ^ 2) := by
  refine congrArg Real.sqrt ?_
  change ∑ i, (C.phys w).length x (C.lapseGradient w x (frame w i)) ^ 2 = _
  simp_rw [phys_length]
  exact form_basis (form (C.g x)).toBilinForm (frame w) b (C.lapseGradient_linear w x r).mk'

/-! ## The reflected defects -/

private theorem reflect_normal : (fun z => C.reflect.N z x) = fun z => -(fun q => C.N q x) (-z) :=
  funext fun z => C.reflect_N z x

private theorem d_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Sphere → E)
    (e : planeAt w) : AngularChain.d (fun q => -z q) w e = -AngularChain.d z w e := by
  change fderiv ℝ (fun y => -(z ∘ Coercivity.radial) y) w.val e.val = _
  rw [fderiv_fun_neg]
  rfl

private theorem H_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Sphere → E)
    (e f : planeAt w) : AngularChain.H (fun q => -z q) w e f = -AngularChain.H z w e f := by
  have h : fderiv ℝ (fun y => -(z ∘ Coercivity.radial) y) =
      fun y => -fderiv ℝ (z ∘ Coercivity.radial) y := funext fun y => fderiv_fun_neg
  change fderiv ℝ (fderiv ℝ fun y => -(z ∘ Coercivity.radial) y) w.val e.val f.val -
    fderiv ℝ (fun y => -(z ∘ Coercivity.radial) y) w.val _ = _
  rw [h,fderiv_fun_neg,_root_.neg_apply,_root_.neg_apply,_root_.neg_apply,AngularChain.H]
  abel

theorem reflect_W (e : planeAt w) : C.reflect.W w x e = C.W (-w) x (turnPlane w e) := by
  change AngularChain.d (fun z => C.reflect.N z x) w e = _
  rw [reflect_normal,d_neg w (fun z => (fun q => C.N q x) (-z)),
    d_antipode (fun q => C.N q x),neg_neg]
  rfl

theorem reflect_angularDefect (e f : planeAt w) : C.reflect.angularDefect w x e f =
    -C.angularDefect (-w) x (turnPlane w e) (turnPlane w f) := by
  change C.reflect.proj w x (AngularChain.H (fun z => C.reflect.N z x) w e f) = _
  rw [reflect_normal,H_neg w (fun z => (fun q => C.N q x) (-z)),
    H_antipode (fun q => C.N q x),reflect_proj,map_neg]
  rfl

theorem reflect_gramDefect (e f : planeAt w) : C.reflect.gramDefect w x e f =
    C.gramDefect (-w) x (turnPlane w e) (turnPlane w f) := by
  change form (C.g x) (C.reflect.W w x e) (C.reflect.W w x f) - ⟪e,f⟫ = _
  rw [reflect_W,reflect_W,← (turnPlane w).inner_map_map e f]
  rfl

theorem reflect_lapseGradient (e : planeAt w) : C.reflect.lapseGradient w x e =
    -C.lapseGradient (-w) x (turnPlane w e) := by
  have h : (fun y => delta C.reflect.b w y e) = fun y => -delta C.b (-w) y (turnPlane w e) := by
    funext y
    change AngularChain.d (fun z => C.reflect.b z y) w e = _
    rw [show (fun z => C.reflect.b z y) = fun z => (fun q => C.b q y) (-z) from
      funext fun z => C.reflect_b z y,d_antipode (fun q => C.b q y)]
    rfl
  change C.reflect.proj w x ((field C.g x).inverse (fderiv ℝ
    (fun y => delta C.reflect.b w y e) x)) = _
  rw [h,fderiv_fun_neg,map_neg,map_neg,reflect_proj]
  rfl

/-- The lengths of the three defects at `ω` are the original ones at `-ω`. -/
theorem reflect_lengths (r : Bounds.Regular C.g C.u) :
    C.reflect.angularLength w x = C.angularLength (-w) x ∧
    C.reflect.gramLength w x = C.gramLength (-w) x ∧
    C.reflect.lapseLength w x = C.lapseLength (-w) x := by
  let b := (frame w).map (turnPlane w)
  have hb (i : Fin 2) : b i = turnPlane w (frame w i) := (frame w).map_apply _ i
  refine ⟨?_,?_,?_⟩
  · rw [C.angularLength_basis (-w) x b]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [reflect_angularDefect,hb,hb]
    exact congrArg (· ^ 2) (C.length_neg (-w) x _)
  · rw [C.gramLength_basis (-w) x b]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [reflect_gramDefect,hb,hb]
  · rw [C.lapseLength_basis (-w) x r b]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    change (C.reflect.phys w).length x (C.reflect.lapseGradient w x (frame w i)) ^ 2 = _
    rw [reflect_lapseGradient,hb]
    exact congrArg (· ^ 2) (C.length_neg (-w) x _)

end Slice

/-! ## The reflected levels -/

/-- The reflection of the vertical axis. -/
def mirror : Mat 3 := Matrix.diagonal ![1,1,-1]

theorem mirror_apply (x : Ambient) :
    euclideanOperator mirror x = WithLp.toLp 2 ![x 0,x 1,-x 2] := by
  refine PiLp.ext fun i => ?_
  rw [euclideanOperator_apply,mirror]
  change (Matrix.diagonal ![(1:ℝ),1,-1] *ᵥ x.ofLp) i = ![x 0,x 1,-x 2] i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp

theorem mirror_point (y : Plane) (s : ℝ) :
    euclideanOperator mirror (Parabolic.Graph.point y s) = Parabolic.Graph.point y (-s) := by
  rw [mirror_apply]
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact (Parabolic.Graph.point_horizontal y s 0).trans
      (Parabolic.Graph.point_horizontal y (-s) 0).symm
  · exact (Parabolic.Graph.point_horizontal y s 1).trans
      (Parabolic.Graph.point_horizontal y (-s) 1).symm
  · exact (congrArg Neg.neg (Parabolic.Graph.point_two y s)).trans
      (Parabolic.Graph.point_two y (-s)).symm

theorem mirror_axis : euclideanOperator mirror (axis 2) = -axis 2 := by
  rw [mirror_apply]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [axis]

namespace Section
variable {u u' : Seed} {w w' : Sphere} {v v' : ℝ} (S : Section u w v)

theorem flip_graph : EntireGraph.F (S.Q * mirror) (fun y => -S.f y) = S.X := by
  funext y
  change euclideanOperator (S.Q * mirror) (Parabolic.Graph.point y (-S.f y)) =
    euclideanOperator S.Q (Parabolic.Graph.point y (S.f y))
  rw [euclideanOperator_mul,mirror_point,neg_neg]

/-- A level as a level of the reflected phase in the opposite direction, with the same graph
parametrization. -/
def flip (hu : ∀ x, u' (x,w') = -u (x,w)) (hw : w' = -w) (hv : v' = -v) : Section u' w' v' where
  Q := S.Q * mirror
  orthogonal := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc S.Qᵀ,S.orthogonal,Matrix.one_mul,
      mirror,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    fin_cases i <;> simp
  vertical := by
    rw [euclideanOperator_mul,mirror_axis,map_neg,S.vertical,hw]
    rfl
  f y := -S.f y
  smooth := S.smooth.neg
  level := by
    change range (EntireGraph.F (S.Q * mirror) fun y => -S.f y) = _
    rw [flip_graph]
    refine S.level.trans (Set.ext fun x => ?_)
    rw [mem_setOf_eq,mem_setOf_eq,hu,hv,neg_inj]
  regular x hx := by
    have hd : Dx u' w' x = -Dx u w x := by
      change fderiv ℝ (fun y => u' (y,w')) x = _
      rw [funext hu]
      exact fderiv_fun_neg
    rw [hd,neg_ne_zero]
    rw [hu,hv,neg_inj] at hx
    exact S.regular x hx

variable (hu : ∀ x, u' (x,w') = -u (x,w)) (hw : w' = -w) (hv : v' = -v)

theorem flip_X : (S.flip hu hw hv).X = S.X := S.flip_graph

theorem flip_gamma (g : Field) (y : Plane) : (S.flip hu hw hv).gamma g y = S.gamma g y := by
  refine Matrix.ext fun i j => ?_
  rw [gamma_apply,gamma_apply,Z,Z,Z,Z,flip_X]

theorem flip_area (g : Field) : (S.flip hu hw hv).area g = S.area g := by
  have h : EntireGraph.chartArea (S.flip hu hw hv).Q g (S.flip hu hw hv).f =
      EntireGraph.chartArea S.Q g S.f := by
    refine congrArg (volume.withDensity) (funext fun y => ?_)
    exact congrArg (fun G : Mat 2 => ENNReal.ofReal √G.det) (S.flip_gamma hu hw hv g y)
  change (EntireGraph.chartArea _ g _).map (S.flip hu hw hv).X =
    (EntireGraph.chartArea S.Q g S.f).map S.X
  rw [h,flip_X]

end Section
end Curvature.Optical.InitialCap
