import Curvature.Alignment.MatrixRoots.Basic
import Curvature.Optical.AngularGeometry.ShearBound
import Curvature.Strategy.Provisional.FaceCharts

/-!
# The normalized frame of a face chart

For the orientation in Definition `st:fd152-2:labels`. The vectors `f = γ^{-1/2}∂_y` of a
transported chart form an orthonormal pair of the screen. The screen volume of an orthonormal pair
is one up to sign, and the volumes of `f` and `∂_y` have the same sign since `γ^{-1/2}` is positive
definite.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Matrix
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Alignment.MatrixRoots (cone invRoot invRoot_eq invRoot_pos)
open Angular (Space Sphere)
open Bel.Null (axis)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (metric_slice)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "std" => EuclideanSpace.basisFun (Fin 2) ℝ

/-! ### Alternating forms on a plane -/

section Alternating
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : AlternatingMap ℝ V ℝ (Fin 4)) (a b : V)

omit [Module ℝ V] in
private theorem form_update (X Y : V) : ![a,b,X,Y] = Function.update ![a,b,0,Y] 2 X := by
  funext i
  fin_cases i <;> rfl

private theorem form_left (X Z Y : V) (r s : ℝ) :
    φ ![a,b,r • X + s • Z,Y] = r * φ ![a,b,X,Y] + s * φ ![a,b,Z,Y] := by
  rw [form_update a b (r • X + s • Z) Y,form_update a b X Y,form_update a b Z Y,
    φ.map_update_add,φ.map_update_smul,φ.map_update_smul,smul_eq_mul,smul_eq_mul]

private theorem form_swap (X Y : V) : φ ![a,b,Y,X] = -φ ![a,b,X,Y] := by
  have h := φ.map_swap ![a,b,X,Y] (i := 2) (j := 3) (by decide)
  rw [← h]
  refine congrArg φ ?_
  funext i
  fin_cases i <;> rfl

private theorem form_same (X : V) : φ ![a,b,X,X] = 0 :=
  φ.map_eq_zero_of_eq _ (i := 2) (j := 3) rfl (by decide)

/-- On a plane an alternating form changes by the determinant. -/
theorem form_plane (X Y : V) (r₀ s₀ r₁ s₁ : ℝ) :
    φ ![a,b,r₀ • X + s₀ • Y,r₁ • X + s₁ • Y] = (r₀*s₁ - s₀*r₁) * φ ![a,b,X,Y] := by
  have hr (Z : V) : φ ![a,b,Z,r₁ • X + s₁ • Y] = r₁ * φ ![a,b,Z,X] + s₁ * φ ![a,b,Z,Y] := by
    rw [form_swap φ a b (r₁ • X + s₁ • Y) Z,form_left,form_swap φ a b Z X,form_swap φ a b Z Y]
    ring
  rw [form_left,hr,hr,form_same,form_same,form_swap φ a b X Y]
  ring

end Alternating

variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {t : ℝ}

/-- The screen area form of the orientation `o`, on the plane orthogonal to `T` and `N`. -/
def screenVolume (T : TransportedDatum S) (o : T.slab.Oriented) (σ : Sign) (θ : Sphere) (p : Event)
    (X Y : ℝ × Space) : ℝ :=
  T.slab.volume o p ![T.slab.T p,(T.phase σ).N p θ,X,Y]

/-- The volume of an orthonormal pair of the screen is one up to sign. -/
theorem screenVolume_pair (o : T.slab.Oriented) {p : Event} (hp : p.1 ∈ Icc 0 S)
    {f : Fin 2 → ℝ × Space} (hf : (T.phase σ).ScreenPair p θ f) :
    screenVolume T o σ θ p (f 0) (f 1)^2 = 1 := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨b,hb⟩ := PositivePhase.exists_frame (P := T.phase σ) hp hθ (o.fibre p)
  have he := hb.screenPair hp hθ
  let m (i a : Fin 2) : ℝ := T.slab.metric p (f i) (axis b a)
  have hx (i : Fin 2) : f i = m i 0 • axis b 0 + m i 1 • axis b 1 :=
    (he.expand hp hθ (hf.fix hp hθ i)).trans (Fin.sum_univ_two _)
  have ho (i j : Fin 2) : m i 0 * m j 0 + m i 1 * m j 1 = if i = j then 1 else 0 := by
    rw [← hf.pair i j]
    conv_rhs => rw [hx j]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have h₀ := ho 0 0
  have h₁ := ho 1 1
  have h₂ := ho 0 1
  simp only [if_true] at h₀ h₁
  rw [if_neg (by decide)] at h₂
  have hv : screenVolume T o σ θ p (axis b 0) (axis b 1) = 1 :=
    (hb.volume_axis hp hθ 0 1).trans (by norm_num [Bel.Null.J])
  have hw : screenVolume T o σ θ p (f 0) (f 1) = m 0 0 * m 1 1 - m 0 1 * m 1 0 := by
    rw [hx 0,hx 1]
    refine (form_plane (T.slab.volume o p) _ _ _ _ _ _ _ _).trans ?_
    exact (congrArg (_ * ·) hv).trans (mul_one _)
  rw [hw]
  linear_combination (m 1 0 ^ 2 + m 1 1 ^ 2) * h₀ + h₁ - (m 0 0 * m 1 0 + m 0 1 * m 1 1) * h₂

namespace FaceChart

variable (C : FaceChart T σ θ)

/-- The coordinate vector `∂_{y^i}` of the chart, tangent to the sections. -/
def tangent (p : ℝ × FaceLabels) (i : Fin 2) : ℝ × Space := (0,spatialDeriv C.X p (0,std i))

open scoped MatrixOrder in
/-- The positive square root `γ^{-1/2}` of the inverse section metric. -/
def rootMatrix (p : ℝ × FaceLabels) : Matrix (Fin 2) (Fin 2) ℝ := CFC.sqrt (C.sectionMatrix p)⁻¹

/-- The frame `f = γ^{-1/2}∂_y`. -/
def rootFrame (p : ℝ × FaceLabels) (i : Fin 2) : ℝ × Space :=
  C.rootMatrix p 0 i • C.tangent p 0 + C.rootMatrix p 1 i • C.tangent p 1

theorem rootMatrix_spec (ht : t ∈ Icc 0 S) (q : FaceLabels) : (C.rootMatrix (t,q)).PosDef ∧
    (C.rootMatrix (t,q))ᵀ * C.sectionMatrix (t,q) * C.rootMatrix (t,q) = 1 := by
  have hγ := C.sectionMatrix_pos ht q
  let s := Einstein.symmetric (C.sectionMatrix (t,q))
    (Matrix.isHermitian_iff_isSymm.mp hγ.isHermitian)
  have hs : s ∈ cone 2 := hγ
  have he : C.rootMatrix (t,q) = invRoot s := (invRoot_eq hs).symm
  have hp : (invRoot s).PosDef := invRoot_pos hs
  let R := (Alignment.MatrixRoots.root s).val
  have hR : R.PosDef := Alignment.MatrixRoots.root_pos hs
  have hq : R^2 = C.sectionMatrix (t,q) := Alignment.MatrixRoots.root_sq hs
  rw [he]
  refine ⟨hp,?_⟩
  rw [show (invRoot s)ᵀ = invRoot s from Matrix.isHermitian_iff_isSymm.mp hp.isHermitian,← hq]
  change R⁻¹ * R^2 * R⁻¹ = 1
  have hu := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  rw [sq,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul,Matrix.mul_nonsing_inv _ hu]

/-- The differential of the phase takes the level component of a label vector. -/
theorem momentum_deriv (ht : t ∈ Icc 0 S) (q w : FaceLabels) :
    T.momentum σ (t,C.X (t,q)) θ (spatialDeriv C.X (t,q) w) = w.1 := by
  have hX := ((C.smooth.spatial ht).differentiable (by simp) q).hasFDerivAt
  have hv : DifferentiableAt ℝ (fun x => T.v σ (t,x) θ) (C.X (t,q)) :=
    ((T.slice_smooth (p := (t,C.X (t,q))) (θ := θ) (σ := σ) ht).differentiable (by simp)
      _).const_mul σ.val
  have hc := hv.hasFDerivAt.comp q hX
  have he : (fun x => T.v σ (t,x) θ) ∘ (fun q => C.X (t,q)) = Prod.fst :=
    funext (C.level t ht)
  rw [he] at hc
  exact DFunLike.congr_fun (hc.unique hasFDerivAt_fst) w

theorem tangent_pair (p : ℝ × FaceLabels) (i k : Fin 2) :
    T.slab.metric (p.1,C.X p) (C.tangent p i) (C.tangent p k) = C.sectionMatrix p i k := by
  rw [metric_slice]
  change _ * 0 * 0 + _ = _
  rw [mul_zero,zero_add]
  rfl

theorem tangent_plane (ht : t ∈ Icc 0 S) (q : FaceLabels) (i : Fin 2) :
    C.tangent (t,q) i ∈ (T.phase σ).plane (t,C.X (t,q)) θ := by
  refine ⟨?_,?_⟩
  · change T.slab.metric (t,C.X (t,q)) (T.slab.T (t,C.X (t,q))) (C.tangent (t,q) i) = 0
    rw [metric_slice]
    change _ * 0 + T.slab.slice (t,C.X (t,q)) 0 _ = 0
    rw [mul_zero,zero_add,map_zero]
    rfl
  · change T.slab.metric (t,C.X (t,q)) ((T.phase σ).N (t,C.X (t,q)) θ) (C.tangent (t,q) i) = 0
    rw [T.phase_N (p := (t,C.X (t,q))) ht,metric_slice]
    change _ * 0 + T.slab.slice (t,C.X (t,q)) (T.b σ (t,C.X (t,q)) θ •
      T.raised σ (t,C.X (t,q)) θ) (spatialDeriv C.X (t,q) (0,std i)) = 0
    rw [mul_zero,zero_add,map_smul,_root_.smul_apply,T.slice_pair_raised (p := (t,C.X (t,q))) ht,
      C.momentum_deriv ht,smul_zero]

/-- The frame `γ^{-1/2}∂_y` is an orthonormal pair of the screen. -/
theorem rootFrame_pair (ht : t ∈ Icc 0 S) (q : FaceLabels) :
    (T.phase σ).ScreenPair (t,C.X (t,q)) θ (C.rootFrame (t,q)) where
  mem i := Submodule.add_mem _ (Submodule.smul_mem _ _ (C.tangent_plane ht q 0))
    (Submodule.smul_mem _ _ (C.tangent_plane ht q 1))
  pair i k := by
    have h := congrFun (congrFun (C.rootMatrix_spec ht q).2 i) k
    rw [Matrix.one_apply] at h
    rw [← h]
    simp only [rootFrame,map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      C.tangent_pair (t,q),Matrix.mul_apply,transpose_apply,Fin.sum_univ_two]
    ring

/-- The volumes of `f` and `∂_y` differ by the positive factor `det γ^{-1/2}`. -/
theorem rootFrame_volume (o : T.slab.Oriented) (p : ℝ × FaceLabels) (z : Event) :
    screenVolume T o σ θ z (C.rootFrame p 0) (C.rootFrame p 1) =
      (C.rootMatrix p).det * screenVolume T o σ θ z (C.tangent p 0) (C.tangent p 1) := by
  refine (form_plane (T.slab.volume o z) _ _ _ _ _ _ _ _).trans ?_
  rw [Matrix.det_fin_two]
  exact congrArg (· * _) (by ring)

/-- The planar basis is positive when `f = γ^{-1/2}∂_y` at time zero is positive in the screen
orientation, `vol(T,N,f₁,f₂) > 0`. -/
def Positive (o : T.slab.Oriented) : Prop := ∀ q : FaceLabels,
  0 < screenVolume T o σ θ (0,C.X (0,q)) (C.rootFrame (0,q) 0) (C.rootFrame (0,q) 1)

/-- Positivity can be tested on the coordinate vectors. -/
theorem positive_iff (o : T.slab.Oriented) : C.Positive o ↔ ∀ q : FaceLabels,
    0 < screenVolume T o σ θ (0,C.X (0,q)) (C.tangent (0,q) 0) (C.tangent (0,q) 1) := by
  refine forall_congr' fun q => ?_
  rw [C.rootFrame_volume]
  exact mul_pos_iff_of_pos_left (C.rootMatrix_spec (zero_time T) q).1.det_pos

/-- In a positive basis the frame `f` has screen volume one. -/
theorem Positive.volume {C : FaceChart T σ θ} {o : T.slab.Oriented} (h : C.Positive o)
    (q : FaceLabels) :
    screenVolume T o σ θ (0,C.X (0,q)) (C.rootFrame (0,q) 0) (C.rootFrame (0,q) 1) = 1 :=
  (pow_eq_one_iff_of_nonneg (h q).le two_ne_zero).mp
    (screenVolume_pair o (p := (0,C.X (0,q))) (zero_time T) (C.rootFrame_pair (zero_time T) q))

end FaceChart

end Curvature.Strategy.Provisional
