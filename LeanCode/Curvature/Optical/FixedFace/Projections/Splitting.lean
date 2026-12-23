import Curvature.Geometry.MetricExtension
import Curvature.Optical.FixedFace.Projections.Along

/-!
# The splitting of a metric bundle along a unit field

For `st:fd109-1:projection-derivatives`. A metric connection on a bundle E with a unit field V
induces the orthogonal connection on `P = V^⊥` and the sum with the scalar connection on
`ℝ ⊕ P`. The isometry `J(r,Y) = rV + Y` has the derivative `(r,Y) ↦ r w - g(Y,w)V` with
`w = ∇V ∈ P`. So the derivatives of `J^*R` and R differ by one such term per slot. The two
summands and the scalar unit are parallel, so restriction to a block commutes with derivatives.
-/

open Function Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Projection

open Chart (Form)

variable {N E : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

/-- A smooth fibre metric with a metric connection and a unit field, at a point of a set with
unique derivatives. -/
structure Normal (γ : Coefficients N E) (g : N → Form E) (V : N → E) (D : Set N) (x : N) :
    Prop where
  mem : x ∈ D
  unique : UniqueDiffWithinAt ℝ D x
  metric : DifferentiableWithinAt ℝ g D x
  field : DifferentiableWithinAt ℝ V D x
  symm : ∀ y ∈ D, ∀ v w, g y v w = g y w v
  unit : ∀ y ∈ D, g y (V y) (V y) = 1
  compatible : ∀ X v w, fderivWithin ℝ g D x X v w = g x (γ x X v) w + g x v (γ x X w)

/-- The orthogonal projection onto `V^⊥`. -/
def orth (g : Form E) (V : E) : E →L[ℝ] E := .id ℝ E - (g V).smulRight V

/-- The projection of `ℝ × E` onto the fibre `ℝ ⊕ V^⊥`. -/
def slot (g : Form E) (V : E) : ℝ × E →L[ℝ] ℝ × E :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod ((orth g V).comp (.snd ℝ ℝ E))

/-- The map `J(r,Y) = rV + Y`. -/
def join (V : E) : ℝ × E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight V + .snd ℝ ℝ E

/-- The error `(r,Y) ↦ r w - g(Y,w)V` of J in one slot. -/
def slotError (g : Form E) (V w : E) : ℝ × E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight w - ((g w).comp (.snd ℝ ℝ E)).smulRight V

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
theorem orth_apply (g : Form E) (V Y : E) : orth g V Y = Y - g V Y • V := rfl

theorem slot_apply (g : Form E) (V : E) (u : ℝ × E) :
    slot g V u = (u.1,u.2 - g V u.2 • V) := rfl

theorem join_apply (V : E) (u : ℝ × E) : join V u = u.1 • V + u.2 := rfl

theorem slotError_apply (g : Form E) (V w : E) (u : ℝ × E) :
    slotError g V w u = u.1 • w - g w u.2 • V := rfl

theorem slot_fix {g : Form E} {V : E} {u : ℝ × E} (h : g V u.2 = 0) : slot g V u = u := by
  rw [slot_apply,h,zero_smul,sub_zero]

theorem slot_screen {g : Form E} {V : E} (h : g V V = 1) (u : ℝ × E) :
    g V (slot g V u).2 = 0 := by
  rw [slot_apply,map_sub,map_smul,h,smul_eq_mul,mul_one,sub_self]

/-- The connection on `ℝ × E` which is the ordinary one on scalars. -/
def source (γ : Coefficients N E) : Coefficients N (ℝ × E) := fun x =>
  ((ContinuousLinearMap.compL ℝ (ℝ × E) E (ℝ × E) (.inr ℝ ℝ E)).comp
    ((ContinuousLinearMap.compL ℝ (ℝ × E) E E).flip (.snd ℝ ℝ E))).comp (γ x)

theorem source_apply (γ : Coefficients N E) (x X : N) (u : ℝ × E) :
    source γ x X u = (0,γ x X u.2) := rfl

section Definitions

variable (γ : Coefficients N E) (g : N → Form E) (V : N → E) (D : Set N)

/-- The derivative of a section of `ℝ ⊕ P`: the ordinary one of the scalar, and the orthogonal
projection of the derivative in E of the second component. -/
def sourceVec (W : N → ℝ × E) (x X : N) : ℝ × E := slot (g x) (V x) (vec (source γ) D W x X)

/-- The induced derivative of a covariant tensor on `ℝ ⊕ P`. The tensor is extended by the
orthogonal projection in every slot, differentiated, and every slot is projected. -/
def sourceTen (G : N → (ℝ × E) [×r]→L[ℝ] ℝ) (x X : N) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  (ten (source γ) D (pull (fun y => slot (g y) (V y)) G) x X).compContinuousLinearMap
    fun _ => slot (g x) (V x)

end Definitions

variable {γ : Coefficients N E} {g : N → Form E} {V : N → E} {D : Set N} {x : N}

theorem sourceVec_eq {W : N → ℝ × E} (hD : UniqueDiffWithinAt ℝ D x)
    (hW : DifferentiableWithinAt ℝ W D x) (X : N) : sourceVec γ g V D W x X =
      (fderivWithin ℝ (fun y => (W y).1) D x X,
        orth (g x) (V x) (vec γ D (fun y => (W y).2) x X)) := by
  have h₁ := (hW.hasFDerivWithinAt.fst).fderivWithin hD
  have h₂ := (hW.hasFDerivWithinAt.snd).fderivWithin hD
  rw [sourceVec,vec,vec,h₁,h₂,source_apply,slot_apply]
  simp only [Prod.fst_add,Prod.snd_add,add_zero]
  rfl

namespace Normal

variable (H : Normal γ g V D x)
include H

theorem slot_diff : DifferentiableWithinAt ℝ (fun y => slot (g y) (V y)) D x := by
  have h : DifferentiableWithinAt ℝ (fun y => orth (g y) (V y)) D x :=
    (differentiableWithinAt_const _).sub
      ((ContinuousLinearMap.smulRightL ℝ E E).differentiableAt.comp_differentiableWithinAt x
        (H.metric.clm_apply H.field) |>.clm_apply H.field)
  have he : (fun y => slot (g y) (V y)) = fun y =>
      (ContinuousLinearMap.inl ℝ ℝ E).comp (.fst ℝ ℝ E) +
        (ContinuousLinearMap.inr ℝ ℝ E).comp ((orth (g y) (V y)).comp (.snd ℝ ℝ E)) := by
    funext y
    refine ContinuousLinearMap.ext fun u => ?_
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [he]
  exact (differentiableWithinAt_const _).add ((differentiableWithinAt_const _).clm_comp
    (h.clm_comp (differentiableWithinAt_const _)))

theorem join_diff : DifferentiableWithinAt ℝ (fun y => join (V y)) D x :=
  (((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E (.fst ℝ ℝ E)).differentiableAt
    |>.comp_differentiableWithinAt x H.field)).add (differentiableWithinAt_const _)

/-- The derivative of a unit field is orthogonal to it. -/
theorem vec_orth (X : N) : g x (V x) (vec γ D V x X) = 0 := by
  have h := ((H.metric.hasFDerivWithinAt.clm_apply H.field.hasFDerivWithinAt).clm_apply
    H.field.hasFDerivWithinAt).fderivWithin H.unique
  have h0 : fderivWithin ℝ (fun y => g y (V y) (V y)) D x = 0 := by
    rw [fderivWithin_congr H.unit (H.unit x H.mem)]
    exact fderivWithin_const_apply _
  rw [h0] at h
  have h1 := DFunLike.congr_fun h X
  simp only [zero_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at h1
  rw [H.compatible] at h1
  have hs := H.symm x H.mem
  rw [vec,map_add]
  rw [hs (γ x X (V x)),hs (fderivWithin ℝ V D x X)] at h1
  linarith

/-- The derivative of J on the fibre `ℝ ⊕ P`. -/
theorem join_error (X : N) {u : ℝ × E} (hu : g x (V x) u.2 = 0) :
    mapDeriv γ (source γ) D (fun y => (join (V y)).comp (slot (g y) (V y))) x X u =
      slotError (g x) (V x) (vec γ D V x X) u := by
  have hQ : DifferentiableWithinAt ℝ (fun y => (join (V y)).comp (slot (g y) (V y))) D x :=
    H.join_diff.clm_comp H.slot_diff
  have h := vec_map (γ := γ) (γ' := source γ) H.unique hQ X u
  have hc := ((H.metric.hasFDerivWithinAt.clm_apply H.field.hasFDerivWithinAt).clm_apply
    (hasFDerivWithinAt_const u.2 x D))
  have hd := (((H.field.hasFDerivWithinAt.const_smul u.1).add
    (hasFDerivWithinAt_const u.2 x D)).sub (hc.smul H.field.hasFDerivWithinAt)).fderivWithin
      H.unique
  have he : (fun y => (join (V y)).comp (slot (g y) (V y)) u) =
      fun y => u.1 • V y + u.2 - g y (V y) u.2 • V y := by
    funext y
    change u.1 • V y + (u.2 - g y (V y) u.2 • V y) = _
    rw [add_sub_assoc]
  have hp : vec γ D V x X = fderivWithin ℝ V D x X + γ x X (V x) := rfl
  have hs : (join (V x)).comp (slot (g x) (V x)) (source γ x X u) =
      γ x X u.2 - g x (V x) (γ x X u.2) • V x := by
    change (0:ℝ) • V x + (γ x X u.2 - g x (V x) (γ x X u.2) • V x) = _
    rw [zero_smul,zero_add]
  have hj : (join (V x)).comp (slot (g x) (V x)) u = u.1 • V x + u.2 := by
    rw [congrFun he x,hu,zero_smul,sub_zero]
  rw [vec,he,hs,hj] at h
  have hd' := DFunLike.congr_fun hd X
  simp only [sub_apply,add_apply,smul_apply,zero_apply,add_zero,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add,
    ContinuousLinearMap.smulRight_apply,hu,zero_smul] at hd'
  rw [H.compatible] at hd'
  have hd2 : fderivWithin ℝ (fun y => u.1 • V y + u.2 - g y (V y) u.2 • V y) D x X =
      u.1 • fderivWithin ℝ V D x X -
        (g x (fderivWithin ℝ V D x X) u.2 + (g x (γ x X (V x)) u.2 + g x (V x) (γ x X u.2))) •
          V x := hd'
  rw [hd2,map_add,map_smul] at h
  rw [eq_sub_of_add_eq h.symm,slotError_apply,hp,map_add,add_apply]
  module

/-- The product rule for the induced derivative on sections of `ℝ ⊕ P`. -/
theorem source_rule {G : N → (ℝ × E) [×r]→L[ℝ] ℝ} (hG : DifferentiableWithinAt ℝ G D x)
    {W : Fin r → N → ℝ × E} (hW : ∀ i, DifferentiableWithinAt ℝ (W i) D x)
    (hs : ∀ i, ∀ y ∈ D, g y (V y) (W i y).2 = 0) (X : N) :
    fderivWithin ℝ (fun y => G y fun i => W i y) D x X =
      sourceTen γ g V D G x X (fun i => W i x) +
        ∑ i, G x (update (fun j => W j x) i (sourceVec γ g V D (W i) x X)) := by
  have he (y : N) (hy : y ∈ D) (i : Fin r) : slot (g y) (V y) (W i y) = W i y :=
    slot_fix (hs i y hy)
  have h := ten_rule (γ := source γ) H.unique (pull_diff hG H.slot_diff) hW X
  have hc : EqOn (fun y => pull (fun y => slot (g y) (V y)) G y fun i => W i y)
      (fun y => G y fun i => W i y) D := fun y hy =>
    congrArg (G y) (funext fun i => he y hy i)
  rw [fderivWithin_congr hc (hc H.mem)] at h
  rw [h]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · change _ = ten (source γ) D _ x X fun i => slot (g x) (V x) (W i x)
    simp only [he x H.mem]
  · refine congrArg (G x) (funext fun j => ?_)
    refine (apply_update (fun _ u => slot (g x) (V x) u) (fun j => W j x) i _ j).trans ?_
    simp only [he x H.mem]
    rfl

omit H in
/-- The induced derivative only depends on the values on the fibres `ℝ ⊕ P`. -/
theorem source_congr (hx : x ∈ D) (hu : ∀ y ∈ D, g y (V y) (V y) = 1)
    {G G' : N → (ℝ × E) [×r]→L[ℝ] ℝ}
    (h : ∀ y ∈ D, ∀ W : Fin r → ℝ × E, (∀ i, g y (V y) (W i).2 = 0) → G y W = G' y W) (X : N) :
    sourceTen γ g V D G x X = sourceTen γ g V D G' x X := by
  have he : EqOn (pull (fun y => slot (g y) (V y)) G) (pull (fun y => slot (g y) (V y)) G') D :=
    fun y hy => ContinuousMultilinearMap.ext fun w =>
      h y hy _ fun i => slot_screen (hu y hy) (w i)
  rw [sourceTen,sourceTen,ten_congr he hx]

/-- The derivatives of `J^*R` and R differ by one term per slot. -/
theorem pull_error {R : N → E [×r]→L[ℝ] ℝ} (hR : DifferentiableWithinAt ℝ R D x) (X : N)
    {W : Fin r → ℝ × E} (hW : ∀ i, g x (V x) (W i).2 = 0) :
    sourceTen γ g V D (pull (fun y => join (V y)) R) x X W =
      ten γ D R x X (fun i => join (V x) (W i)) +
        ∑ i, R x (update (fun j => join (V x) (W j)) i
          (slotError (g x) (V x) (vec γ D V x X) (W i))) := by
  have hQ : DifferentiableWithinAt ℝ (fun y => (join (V y)).comp (slot (g y) (V y))) D x :=
    H.join_diff.clm_comp H.slot_diff
  have h := ten_pull (γ := γ) (γ' := source γ) H.unique hR hQ X W
  have hw (i : Fin r) : slot (g x) (V x) (W i) = W i := slot_fix (hW i)
  have he : sourceTen γ g V D (pull (fun y => join (V y)) R) x X W =
      ten (source γ) D (pull (fun y => (join (V y)).comp (slot (g y) (V y))) R) x X W := by
    change ten (source γ) D _ x X (fun i => slot (g x) (V x) (W i)) = _
    simp only [hw]
    rfl
  rw [he,h]
  simp only [ContinuousLinearMap.comp_apply,hw,H.join_error X (hW _)]

end Normal

/-! ## Blocks -/

/-- The whole fibre `ℝ ⊕ P`, or one of its two parallel summands. -/
inductive Part
  | all | normal | screen

/-- The projection of `ℝ ⊕ P` onto a part. -/
def Part.map : Part → ℝ × E →L[ℝ] ℝ × E
  | all => .id ℝ _
  | normal => (ContinuousLinearMap.fst ℝ ℝ E).prod 0
  | screen => (0 : ℝ × E →L[ℝ] ℝ).prod (.snd ℝ ℝ E)

theorem Part.source (c : Part) (x X : N) (u : ℝ × E) :
    source γ x X (c.map u) = c.map (source γ x X u) := by
  cases c <;> simp [Part.map,source_apply]

theorem Part.slot (c : Part) (g : Form E) (V : E) (u : ℝ × E) :
    Projection.slot g V (c.map u) = c.map (Projection.slot g V u) := by
  cases c <;> simp [Part.map,slot_apply]

/-- Restriction to a block of slots commutes with the induced derivative. -/
theorem Normal.source_part (H : Normal γ g V D x) {G : N → (ℝ × E) [×r]→L[ℝ] ℝ}
    (hG : DifferentiableWithinAt ℝ G D x) (c : Fin r → Part) (X : N) :
    sourceTen γ g V D (fun y => (G y).compContinuousLinearMap fun i => (c i).map) x X =
      (sourceTen γ g V D G x X).compContinuousLinearMap fun i => (c i).map := by
  have h := ten_const (γ := source γ) H.unique (pull_diff hG H.slot_diff)
    (fun i => (c i).map) X fun i v => (c i).source x X v
  have he : pull (fun y => slot (g y) (V y))
      (fun y => (G y).compContinuousLinearMap fun i => (c i).map) =
      fun y => (pull (fun y => slot (g y) (V y)) G y).compContinuousLinearMap
        fun i => (c i).map := by
    funext y
    refine ContinuousMultilinearMap.ext fun w => ?_
    exact congrArg (G y) (funext fun i => ((c i).slot (g y) (V y) (w i)).symm)
  rw [sourceTen,he,h]
  refine ContinuousMultilinearMap.ext fun w => ?_
  exact congrArg (ten (source γ) D _ x X) (funext fun i => ((c i).slot (g x) (V x) (w i)).symm)

/-- The row with first argument `(1,0)` commutes with the induced derivative. -/
theorem Normal.source_row (H : Normal γ g V D x) {G : N → (ℝ × E) [×r+1]→L[ℝ] ℝ}
    (hG : DifferentiableWithinAt ℝ G D x) (X : N) :
    sourceTen γ g V D (fun y => (G y).curryLeft (1,0)) x X =
      (sourceTen γ g V D G x X).curryLeft (1,0) := by
  have hu (y : N) : slot (g y) (V y) (1,0) = (1,0) := slot_fix (map_zero _)
  have h := ten_row (γ := source γ) H.unique (pull_diff hG H.slot_diff) (1,0) X (by
    rw [source_apply,map_zero]
    rfl)
  have hc (y : N) (w : Fin r → ℝ × E) : (Fin.cons (1,0) fun i => slot (g y) (V y) (w i) :
      Fin (r+1) → ℝ × E) = fun i => slot (g y) (V y) ((Fin.cons (1,0) w :
        Fin (r+1) → ℝ × E) i) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero,Fin.cons_zero,hu]
    · rw [Fin.cons_succ,Fin.cons_succ]
  have he : pull (fun y => slot (g y) (V y)) (fun y => (G y).curryLeft (1,0)) =
      fun y => (pull (fun y => slot (g y) (V y)) G y).curryLeft (1,0) := by
    funext y
    refine ContinuousMultilinearMap.ext fun w => ?_
    exact congrArg (G y) (hc y w)
  rw [sourceTen,he,h]
  refine ContinuousMultilinearMap.ext fun w => ?_
  exact congrArg (ten (source γ) D _ x X) (hc x w)

end Curvature.Optical.FixedFace.Projection
