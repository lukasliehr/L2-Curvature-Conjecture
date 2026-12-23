import Curvature.Coulomb.Data.ConnectionVariation
import Curvature.Coulomb.Data.FrameSetting

/-!
# The rotational one-form of a Fermi frame

First part of `st:fd042-1:transport-bounds`. The rotational one-forms of a frame on the leaves form
a smooth family through the caps. The field `∂_t = nT` commutes with the constant fields, so the
transport equation gives `Γ̇ = n(F + W)` with the curvature source F and the acceleration source W.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function VectorField
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ, X)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Slab

variable {S : Set ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem slab_const (c : F) : Slab.Smooth S fun _ : Event => c := fun _ _ =>
  ⟨univ,fun _ => c,isOpen_univ,mem_univ _,contDiffOn_const,EventuallyEq.rfl⟩

/-- A family of linear maps is smooth if its values on vectors are smooth. -/
theorem slab_clm {L : Event → X →L[ℝ] F} (h : ∀ v, Slab.Smooth S fun z => L z v) :
    Slab.Smooth S L := by
  have hs := slab_comp (slab_pi fun k : Fin 3 => h (axis k))
    (a := fun v : Fin 3 → F => ∑ k, (EuclideanSpace.proj k : X →L[ℝ] ℝ).smulRight (v k))
    (ContDiff.sum fun k _ => (ContinuousLinearMap.smulRightL ℝ X F
      (EuclideanSpace.proj k)).contDiff.comp (contDiff_apply ℝ F k))
  refine fun z hz => (hs z hz).congr (Eventually.of_forall fun y => ?_)
  refine ContinuousLinearMap.ext fun v => ?_
  conv_rhs => rw [← sum_axis v,map_sum]
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun k _ => (map_smul (L y) (v k) (axis k)).symm

theorem slab_apply {L : Event → X →L[ℝ] F} {v : Event → X} (hL : Slab.Smooth S L)
    (hv : Slab.Smooth S v) : Slab.Smooth S fun z => L z (v z) :=
  slab_comp (slab_pair hL hv) (a := fun p : (X →L[ℝ] F) × X => p.1 p.2)
    (contDiff_fst.clm_apply contDiff_snd)

theorem slab_add {f g : Event → F} (hf : Slab.Smooth S f) (hg : Slab.Smooth S g) :
    Slab.Smooth S fun z => f z + g z :=
  slab_comp (slab_pair hf hg) (a := fun p : F × F => p.1 + p.2) (contDiff_fst.add contDiff_snd)

theorem slab_matrix {L : Event → Mat₃} (h : ∀ i j, Slab.Smooth S fun z => L z i j) :
    Slab.Smooth S L := by
  have hs := slab_comp (slab_pi fun q : Fin 3 × Fin 3 => h q.1 q.2)
    (a := fun v : Fin 3 × Fin 3 → ℝ => ∑ q, v q • Matrix.single q.1 q.2 (1:ℝ))
    (ContDiff.sum fun q _ => (contDiff_apply ℝ ℝ q).smul contDiff_const)
  exact fun z hz => (hs z hz).congr (Eventually.of_forall fun y => (matrix_sum (L y)).symm)

end Slab

namespace Leaf

variable {J : Time.Domain} (P : SlabMetric J) (r : J) (x : X)

theorem symbols_slab (u : X) : Slab.Smooth J.carrier fun z : Event => symbols P z.1 z.2 u :=
  slab_clm fun v => symbols_smooth P u v

/-- `D_Y V = ∇_Y V - k(Y,V)T` on a leaf, for coefficients which depend on time. -/
theorem derivative_lift {V : Event → X} (hV : Slab.Smooth J.carrier V) (u : X) :
    P.lorentzian.toSmoothMetric.vectorDerivative (lift V) (slice r x) (push r x u) =
      push r x (nabla P r (fun y => V (r.val,y)) x u) -
        second P r x u (V (r.val,x)) • T P (slice r x) := by
  have hT : dι (slice r x) (T P (slice r x)) = P.T (r.val,x) := P.normal_eq (slice r x)
  apply (incl_invertible (slice r x)).injective
  rw [P.connection (spatial_slab hV) (dι_lift V),dι_push,map_sub,map_smul,dι_push,hT]
  exact cov_spatial P r x hV u

theorem Γ_symm {p : Event} (hp : p ∈ P.slab) (U W : Event) : P.Γ p U W = P.Γ p W U := by
  apply (P.metric_invertible hp).injective
  refine ContinuousLinearMap.ext fun Z => ?_
  rw [P.Γ_apply hp,P.Γ_apply hp,dh_symm P hp Z U.2 W.2]
  ring

/-- The field `∂_t`. -/
def timeField (q : J × X) : TangentSpace A q := (dι q).inverse ((1:ℝ),(0:X))

theorem dι_timeField (q : J × X) : dι q (timeField q) = (1,0) :=
  (incl_invertible q).self_apply_inverse _

theorem timeField_smooth : SmoothField A (timeField (J := J)) :=
  SlabMetric.smooth_field (F := fun _ => ((1:ℝ),(0:X))) (slab_const _) dι_timeField

/-- `∂_t = nT`. -/
theorem timeField_eq (q : J × X) : timeField q = P.n (incl q) • T P q := by
  apply (incl_invertible q).injective
  have hn := (P.n_pos (incl_mem q)).ne'
  rw [dι_timeField,map_smul,P.normal_eq]
  exact Prod.ext (mul_inv_cancel₀ hn).symm (smul_zero _).symm

include P in
/-- The field `∂_t` commutes with the constant spatial fields. -/
theorem time_bracket (u : X) (q : J × X) : mlieBracket A timeField (constant u) q = 0 := by
  have hp := incl_mem q
  rw [← Cartan.torsion P.lorentzian.toSmoothMetric]
  apply (incl_invertible q).injective
  rw [map_sub,map_zero,Cartan.cov,Cartan.cov,
    P.connection (F := fun _ => ((0:ℝ),u)) (slab_const _) (dι_constant u),
    P.connection (F := fun _ => ((1:ℝ),(0:X))) (slab_const _) dι_timeField,dι_timeField,dι_constant,
    P.cov_apply,P.cov_apply,Γ_symm P hp (0,u)]
  simp only [fderivWithin_fun_const,Pi.zero_apply,_root_.zero_apply,zero_add,sub_self]

variable (E : Fin 3 → Event → X)

open Classical in
/-- The rotational one-forms `Γ_ab(Y) = g(∇_Y E_b,E_a)` of the leaves. -/
def rotation (t : ℝ) : Field X Mat₃ 1 :=
  if ht : t ∈ J.carrier then
    rotational (riemannian P ⟨t,ht⟩).toSmoothMetric fun i y => E i (t,y) else 0

theorem rotation_eq : rotation P E r.val =
    rotational (riemannian P r).toSmoothMetric fun i y => E i (r.val,y) := dif_pos r.property

variable {E} (hE : ∀ i, Slab.Smooth J.carrier (E i))
include hE

theorem rotation_apply (u : X) (a b : Fin 3) : rotation P E r.val x ![u] a b =
    P.h (r.val,x) (fderiv ℝ (fun y => E b (r.val,y)) x u +
      symbols P r.val x u (E b (r.val,x))) (E a (r.val,x)) := by
  rw [rotation_eq]
  exact congrArg (fun v : X => P.h (r.val,x) v (E a (r.val,x)))
    (vectorDerivative_cartesian (riemannian P r) ((hE b).spatial r.property) x u)

/-- The rotational one-forms are smooth up to the time faces. -/
theorem rotation_smooth : SmoothFields J.carrier (rotation P E) := by
  intro K z hz
  have h : Slab.Smooth J.carrier fun z : Event => Matrix.of fun a b : Fin 3 =>
      P.h z (fderiv ℝ (fun y => E b (z.1,y)) z.2 (axis (K 0)) +
        symbols P z.1 z.2 (axis (K 0)) (E b z)) (E a z) :=
    slab_matrix fun a b => slab_apply (slab_apply P.smooth_h (slab_add
      (slab_spatial (hE b) (axis (K 0))) (slab_apply (symbols_slab P (axis (K 0))) (hE b)))) (hE a)
  refine (h z hz).congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  ext a b
  have hK : (tupleAxis K : Fin 1 → X) = ![axis (K 0)] := funext fun k => by
    rw [Fin.fin_one_eq_zero k]
    rfl
  rw [hK]
  exact (rotation_apply P ⟨y.1,hy.1⟩ y.2 hE (axis (K 0)) a b).symm

end Leaf

namespace BufferData

variable {s b c l C_S H t : ℝ} {B : BufferData s b c l C_S H} {E : Fin 3 → Event → X}

/-- The sum `F + W` of the curvature source and the acceleration source on a leaf. -/
def source (B : BufferData s b c l C_S H) (E : Fin 3 → Event → X) (r : B.J) : Field X Mat₃ 1 :=
  fun x => Leaf.curvatureSource B.space r (fun i y => E i (r.val,y)) x +
    accelerationSource (Leaf.metric B.space r) (fun i y => E i (r.val,y))
      (Leaf.acceleration B.space r) (Leaf.k B.space r) x

/-- On tangent vectors of a leaf the spacetime one-form is the rotational one-form. -/
theorem IsFrame.form_rotation (h : IsFrame B E) (r : B.J) (x u : X) (a b' : Fin 3) :
    Transport.form h.setting (fun i => Leaf.lift (E i)) (slice r x) (Leaf.push r x u) a b' =
      Leaf.rotation B.space E r.val x ![u] a b' := by
  have hd := Leaf.derivative_lift B.space r x (h.slab b') u
  have hp := Leaf.push_pair B.space r x
    (Leaf.nabla B.space r (fun y => E b' (r.val,y)) x u) (E a (r.val,x))
  have hn := Leaf.push_normal B.space r x (E a (r.val,x))
  change B.space.field (slice r x) (B.space.lorentzian.toSmoothMetric.vectorDerivative
    (Leaf.lift (E b')) (slice r x) (Leaf.push r x u)) (Leaf.lift (E a) (slice r x)) = _
  rw [hd,Leaf.lift_slice,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,hp,hn,smul_zero,
    sub_zero,Leaf.rotation_eq]
  rfl

/-- `Γ̇ = n(F + W)` on every leaf, through both caps. -/
theorem IsFrame.rotation_dot (h : IsFrame B E) (hE : ∀ i, Leaf.Fermi B.space (Leaf.lift (E i)))
    (r : B.J) (x : X) : dot B.J.carrier (Leaf.rotation B.space E) r.val x =
      B.space.n (r.val,x) • source B E r x := by
  have hs := Leaf.rotation_smooth B.space h.slab
  refine MultilinearMap.ext fun v => ?_
  obtain ⟨u,rfl⟩ : ∃ u : X, v = ![u] := ⟨v 0,funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl⟩
  ext a b'
  let F : Event → ℝ := fun z => Leaf.rotation B.space E z.1 z.2 ![u] a b'
  have hF : Slab.Smooth B.J.carrier F :=
    slab_comp (hs.eval ![u]) (Matrix.entryLinearMap ℝ ℝ a b').toContinuousLinearMap.contDiff
  have hr := SlabMetric.restrict_deriv (P := B.space) (q := slice r x)
    (SlabMetric.slab_differentiable hF (Leaf.slab_mem B.space r x)) (Leaf.timeField (slice r x))
  have h₁ : HasDerivWithinAt (fun s => F (s,x))
      (dot B.J.carrier (Leaf.rotation B.space E) r.val x ![u] a b') B.J.carrier r.val :=
    linear_hasDeriv (Matrix.entryLinearMap ℝ ℝ a b') (hs.deriv r.property x ![u])
  have h₂ := (h₁.derivWithin (time_unique B.J _ r.property)).symm.trans
    (Leaf.time_deriv B.space r x hF)
  have ht := (h.fermi hE).transport (S := Leaf.timeField) (X := Leaf.constant u)
    (φ := fun q => B.space.n (incl q)) (fun q _ => Leaf.timeField_smooth q)
    (fun q _ => Leaf.constant_smooth u q) (fun q _ => Leaf.timeField_eq B.space q)
    (mem_univ (slice r x)) a b'
  have hf : (fun q : B.J × X => Transport.form h.setting (fun i => Leaf.lift (E i)) q
      (Leaf.constant u q) a b') = F ∘ incl := funext fun q => by
    have hc : Leaf.constant u (slice q.1 q.2) = Leaf.push q.1 q.2 u :=
      Leaf.constant_slice q.1 u q.2
    exact (congrArg (fun w => Transport.form h.setting (fun i => Leaf.lift (E i))
      (slice q.1 q.2) w a b') hc).trans (h.form_rotation q.1 q.2 u a b')
  have hc : Leaf.constant u (slice r x) = Leaf.push r x u := Leaf.constant_slice r u x
  rw [hf,Leaf.time_bracket B.space u,map_zero,Matrix.zero_apply,sub_zero,hr,Leaf.dι_timeField,
    hc] at ht
  have hl (i : Fin 3) : Leaf.lift (E i) (slice r x) = Leaf.push r x (E i (r.val,x)) :=
    Leaf.lift_slice (E i) r x
  have ha (i : Fin 3) : B.space.field (slice r x) (h.setting.acceleration (slice r x))
      (Leaf.push r x (E i (r.val,x))) = Leaf.metric B.space r x (Leaf.acceleration B.space r x)
        (E i (r.val,x)) := by
    rw [← hl]
    exact Leaf.acceleration_pair B.space r x (Leaf.dι_lift (E i))
  simp only [hl,ha] at ht
  refine h₂.trans (ht.trans ?_)
  rw [add_sub_assoc]
  rfl

end BufferData
end Curvature.Coulomb
