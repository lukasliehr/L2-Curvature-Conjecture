import Curvature.Optical.FixedFace.Ordinary.Signed

/-!
# Screen tensors of the signed data as slice tensors

For `st:fd109-2:ordinary-data` and `st:first-optical:fixed-ordinary:energy`. A covariant screen
tensor of the signed data is represented by a slice tensor when both agree on the screen parts of
all arguments. The projected derivative of a represented field is represented by `∇^P` of the
slab, in every rank and every spacetime direction. Both sides obey the same product rule on the
projections of constant vectors.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open AngularGeometry (one one_apply two two_apply)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Projection
open Tensor (oneFormEquiv)
open scoped NormalFoliation

local notation "𝓐" => 𝓘(ℝ,ℝ × ChartSpace)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {p : ChartPoint} {r : ℕ}

/-- The projection of a spacetime vector onto the screen. -/
def screenPart (p : ChartPoint) : ChartPoint →L[ℝ] ChartSpace :=
  (orth (B.g p) (V B C.U p)).comp (.snd ℝ ℝ ChartSpace)

theorem orth_screen (hp : p ∈ Lapse.slab S) (Y : ChartSpace) :
    B.g p (V B C.U p) (orth (B.g p) (V B C.U p) Y) = 0 := by
  rw [orth_apply,map_sub,map_smul,C.V_unit hp,smul_eq_mul,mul_one,sub_self]

theorem orth_fix {Y : ChartSpace} (h : B.g p (V B C.U p) Y = 0) :
    orth (B.g p) (V B C.U p) Y = Y := by rw [orth_apply,h,zero_smul,sub_zero]

theorem orth_idem (hp : p ∈ Lapse.slab S) (Y : ChartSpace) :
    orth (B.g p) (V B C.U p) (orth (B.g p) (V B C.U p) Y) = orth (B.g p) (V B C.U p) Y :=
  C.orth_fix (C.orth_screen hp Y)

/-- The connection on slice vectors is the spatial part of the spacetime connection. -/
theorem _root_.Curvature.Optical.FixedFace.vec_slice (hp : p ∈ Lapse.slab S)
    {Y : ChartPoint → ChartSpace} (hY : DifferentiableWithinAt ℝ Y (Lapse.slab S) p)
    (W : ChartPoint) : vec (slice B.toFramed id (Lapse.slab S)) (Lapse.slab S) Y p W =
      (B.derivative (fun y => (0,Y y)) p W).2 := by
  refine (vec_along (B := B.toFramed) (φ := id) hY (mapsTo_id _) differentiableWithinAt_id
    (B.unique p hp) hp W).trans ?_
  rw [slab_deriv B.length hp]
  rfl

/-- The covariant screen tensor F of the signed data is given by the slice tensor R. -/
def Represents (F : Tensor.Field (ℝ × ChartSpace) (Interior B) 0 r)
    (R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ) : Prop :=
  ∀ (q : Interior B) (w : Fin r → TangentSpace 𝓐 q),
    value (F q) w = R (slabPoint q) fun i => C.screenPart (slabPoint q) (w i)

variable {C}

namespace Represents

variable {F G : Tensor.Field (ℝ × ChartSpace) (Interior B) 0 r}
  {R Q : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}

theorem add (hF : C.Represents F R) (hG : C.Represents G Q) :
    C.Represents (F+G) fun p => R p + Q p := fun q w => by
  rw [Pi.add_apply,value,map_add]
  exact congrArg₂ (· + ·) (hF q w) (hG q w)

theorem neg (hF : C.Represents F R) : C.Represents (-F) fun p => -R p := fun q w => by
  rw [Pi.neg_apply,value,map_neg]
  exact congrArg Neg.neg (hF q w)

theorem sub (hF : C.Represents F R) (hG : C.Represents G Q) :
    C.Represents (F-G) fun p => R p - Q p := fun q w => by
  rw [Pi.sub_apply,value,map_sub]
  exact congrArg₂ (· - ·) (hF q w) (hG q w)

/-- On screen vectors the two tensors agree. -/
theorem on_screen (hF : C.Represents F R) (q : Interior B) {w : Fin r → ChartSpace}
    (hw : ∀ i, B.g (slabPoint q) (V B C.U (slabPoint q)) (w i) = 0) :
    value (F q) (fun i => ((0,w i) : ChartPoint)) = R (slabPoint q) w :=
  (hF q _).trans (congrArg (R (slabPoint q)) (funext fun i => C.orth_fix (hw i)))

end Represents

/-- **The projected derivative.** On the open product `∇^P_Z` of a represented screen tensor is
represented by `∇^P_Z` of the slab. -/
theorem derivative_represents {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (ℝ × ChartSpace)) {F : Tensor.Field (ℝ × ChartSpace) (Interior B) 0 r}
    {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} (hF : C.signed.screen.IsForm b F)
    (h : C.Represents F R) (hR : ContDiffOn ℝ ∞ R (Lapse.slab S))
    {Z : TangentField (ℝ × ChartSpace) (Interior B)} {Z' : ChartPoint → ChartPoint}
    (hZ : ∀ q, Z q = Z' (slabPoint q)) :
    C.Represents (C.signed.screen.derivative b Z F) fun p => C.nablaP R p (Z' p) := fun q w => by
  have hp := slabPoint_mem q
  -- the projections of constant slice vectors as test fields
  let Y : Fin r → ChartPoint → ChartSpace := fun i y =>
    orth (B.g y) (V B C.U y) (w i : ChartPoint).2
  have hY (i) : ContDiffOn ℝ ∞ (Y i) (Lapse.slab S) := C.orth_smooth.clm_apply contDiffOn_const
  let Y' : Fin r → TangentField (ℝ × ChartSpace) (Interior B) := fun i =>
    openField fun y => (0,Y i y)
  have hY' (i) : ContDiffOn ℝ ∞ (fun y => ((0,Y i y) : ChartPoint)) (Lapse.slab S) :=
    contDiffOn_const.prodMk (hY i)
  have hv (i) : C.signed.screen.IsVector (Y' i) :=
    ⟨(open_section (smoothVector_of B (hY' i))).contMDiffOn,fun x _ =>
      (C.signed_screen x _).mpr ⟨rfl,C.orth_screen (slabPoint_mem x) _⟩⟩
  have hw : value (C.signed.screen.derivative b Z F q) w =
      value (C.signed.screen.derivative b Z F q) fun i => Y' i q := by
    rw [ScreenField.derivative,ScreenField.projectForm_value,ScreenField.projectForm_value]
    refine congrArg (value _) (funext fun i => ?_)
    exact (C.signed_proj q (w i)).trans
      ((C.signed.screen.fibre q).proj_eq ((hv i).2 q (mem_univ q))).symm
  rw [hw,C.signed.screen.derivative_value (mem_univ q) hF Z hv]
  have hr := C.nablaP_rule hp ((hR _ hp).differentiableWithinAt (by simp))
    (fun i => ((hY i) _ hp).differentiableWithinAt (by simp))
    (fun i y hy => C.orth_screen hy _) (Z' (slabPoint q))
  have ha : act Z (fun x => value (F x) fun i => Y' i x) q =
      fderivWithin ℝ (fun y => R y fun i => Y i y) (Lapse.slab S) (slabPoint q)
        (Z' (slabPoint q)) := by
    have he : (fun x : Interior B => value (F x) fun i => Y' i x) =
        fun x => (fun y => R y fun i => Y i y) (slabPoint x) := funext fun x =>
      h.on_screen x fun i => C.orth_screen (slabPoint_mem x) _
    rw [act,he,hZ q]
    exact interior_diff (eval_smooth hR hY) q _
  rw [ha,hr]
  refine sub_eq_iff_eq_add.mpr (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_))
  have hd : C.signed.screen.vectorDerivative Z (Y' i) q =
      ((0,orth (B.g (slabPoint q)) (V B C.U (slabPoint q)) (vec (slice B.toFramed id
        (Lapse.slab S)) (Lapse.slab S) (Y i) (slabPoint q) (Z' (slabPoint q)))) : ChartPoint) := by
    refine (C.signed_proj q _).trans (congrArg (fun v => ((0,orth _ _ v) : ChartPoint)) ?_)
    have h₁ := interior_derivative (hY' i) (fun _ => rfl) q (Z' (slabPoint q))
    refine Eq.trans ?_ (vec_slice hp (((hY i) _ hp).differentiableWithinAt (by simp)) _).symm
    rw [← h₁,← hZ q]
    rfl
  refine ((h q _).trans (congrArg (R (slabPoint q)) (funext fun j => ?_))).symm
  by_cases hj : j = i
  · subst hj
    rw [update_self,update_self]
    exact (congrArg (C.screenPart (slabPoint q)) hd).trans (C.orth_idem hp _)
  · rw [update_of_ne hj,update_of_ne hj]
    exact C.orth_idem hp _

end Curvature.Optical.FixedFace.Charts
