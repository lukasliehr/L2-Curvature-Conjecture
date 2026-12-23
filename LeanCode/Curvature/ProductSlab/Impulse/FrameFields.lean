import Curvature.ProductSlab.Impulse.Cylinder
import Curvature.Restart.Completed.Spaces.Metrics

/-!
# Frame fields of a graph path

The maps of Lemma `st:fd161-1:frame-maps`. The normal entry w, the derivatives `e_iv` and the second
derivatives `∂_i∂_kv`, `(∇²v)(e_i,e_k)`, `e_ie_kv` are combinations of the coordinate fields of the
cylinder lemma. The coefficients contain the frame, its first spatial derivatives and the connection
of the slice, so they are continuous on the closed slab and bounded on the cylinder.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.Wave.Normal.NormalMetric

open Restart.Completed (LeafMetrics)

/-- The slices of a normal metric. -/
theorem leafMetrics {a b Λ : ℝ} (N : NormalMetric a b Λ) :
    LeafMetrics (fun t x => N.leaf (t,x)) a b Λ where
  lt := N.lt
  smooth := by
    change ContDiffOn ℝ ∞ (fun p => RicciCoordinates.form (N.g p)) (strip a b)
    unfold RicciCoordinates.form
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (smooth_entry N.smooth_g i j).smul contDiffOn_const
  elliptic _ ht _ := N.leaf_elliptic ⟨ht,mem_univ _⟩

end Curvature.Wave.Normal.NormalMetric

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Restart.Completed (Graph cov cov_apply cov₂ cov₂_apply differential leafHessian)
open Wave (Point)
open Wave.Normal

/-- Labels of the normal entry, `e_iv`, `∂_i∂_kv`, `(∇²v)(e_i,e_k)` and `e_ie_kv`. -/
inductive FrameField
  | normal
  | first (i : Fin 3)
  | partials (i k : Fin 3)
  | hessian (i k : Fin 3)
  | second (i k : Fin 3)
  deriving DecidableEq, Fintype

theorem sum_fields {M : Type*} [AddCommMonoid M] (f : PathField → M) :
    ∑ V, f V = f .position + f .velocity + ∑ i, f (.first i) + ∑ i, ∑ k, f (.second i k) := by
  let e : PathField ≃ (Unit ⊕ Unit) ⊕ (Fin 3 ⊕ Fin 3 × Fin 3) :=
    { toFun := fun V => match V with
        | .position => .inl (.inl ())
        | .velocity => .inl (.inr ())
        | .first i => .inr (.inl i)
        | .second i k => .inr (.inr (i,k))
      invFun := fun s => match s with
        | .inl (.inl _) => .position
        | .inl (.inr _) => .velocity
        | .inr (.inl i) => .first i
        | .inr (.inr (i,k)) => .second i k
      left_inv := fun V => by cases V <;> rfl
      right_inv := fun s => by rcases s with (_ | _) | (_ | _) <;> rfl }
  rw [← e.symm.sum_comp f,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [Finset.univ_unique,Finset.sum_singleton]
  exact (add_assoc _ _ _).symm

namespace Slab

variable {S Λ : ℝ} (G : Slab S Λ)

/-- The derivative `D_{e_i}e_k` in the coordinates of the slice. -/
def frameDeriv (i k : Fin 3) (p : Point 3) : Space :=
  fderiv ℝ (fun y => G.e k (p.1,y)) p.2 (G.e i p)

/-- The connection term `Γ(e_i,e_k)` of the slice metric. -/
def frameConnection (i k : Fin 3) (p : Point 3) : Space :=
  Chart.christoffel (fun y => G.leaf (p.1,y)) p.2 (G.e i p) (G.e k p)

/-- The field `∇_{e_i}e_k` of the slice connection. -/
def frameCovariant (i k : Fin 3) (p : Point 3) : Space :=
  G.frameDeriv i k p + G.frameConnection i k p

theorem frameDeriv_continuous (i k : Fin 3) : ContinuousOn (G.frameDeriv i k) (strip 0 S) :=
  (Restart.Completed.spatial_continuous (f := fun t x => G.e k (t,x)) G.lt (G.smooth_e k)).clm_apply
    (G.smooth_e i).continuousOn

theorem frameConnection_continuous (i k : Fin 3) :
    ContinuousOn (G.frameConnection i k) (strip 0 S) :=
  (G.leafMetrics.christoffel_continuous.clm_apply (G.smooth_e i).continuousOn).clm_apply
    (G.smooth_e k).continuousOn

end Slab

namespace FrameField

variable {S Λ : ℝ} (G : Slab S Λ)

/-- The coefficients of a frame field in the coordinate fields. -/
def coeff : FrameField → PathField → Point 3 → ℝ
  | .normal, .velocity => fun _ => 1
  | .first i, .first a => fun p => G.e i p a
  | .partials i k, .second a b => fun _ => if a = i ∧ b = k then 1 else 0
  | .hessian i k, .second a b => fun p => G.e i p a * G.e k p b
  | .hessian i k, .first c => fun p => -G.frameConnection i k p c
  | .second i k, .second a b => fun p => G.e i p a * G.e k p b
  | .second i k, .first b => fun p => G.frameDeriv i k p b
  | _, _ => 0

theorem coeff_continuous (F : FrameField) (V : PathField) :
    ContinuousOn (F.coeff G V) (strip 0 S) := by
  have he (i a : Fin 3) : ContinuousOn (fun p => G.e i p a) (strip 0 S) :=
    (EuclideanSpace.proj a : Space →L[ℝ] ℝ).continuous.comp_continuousOn (G.smooth_e i).continuousOn
  have hd (i k c : Fin 3) : ContinuousOn (fun p => G.frameDeriv i k p c) (strip 0 S) :=
    (EuclideanSpace.proj c : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      (G.frameDeriv_continuous i k)
  have hc (i k c : Fin 3) : ContinuousOn (fun p => G.frameConnection i k p c) (strip 0 S) :=
    (EuclideanSpace.proj c : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      (G.frameConnection_continuous i k)
  cases F <;> cases V <;> first
    | exact continuousOn_const
    | exact he _ _
    | exact (he _ _).mul (he _ _)
    | exact (hc _ _ _).neg
    | exact hd _ _ _

variable {η : Ioc (0:ℝ) 1}

/-- The frame fields of an element of the graph space on the slice at time t. -/
def value (F : FrameField) (t : ℝ) (u : Graph η) (x : Space) : ℂ := match F with
  | .normal => (Graph.velocity u).value x
  | .first i => differential (Graph.position u) x (G.e i (t,x))
  | .partials i k => Graph.hessian u x i k
  | .hessian i k => leafHessian (fun y => G.leaf (t,y)) u x (G.e i (t,x)) (G.e k (t,x))
  | .second i k => cov₂ (Graph.hessian u x) (G.e i (t,x)) (G.e k (t,x)) +
      differential (Graph.position u) x (G.frameDeriv i k (t,x))

theorem cov₂_sum (H : Sobolev.Gradient 3 (Sobolev.Gradient 3 ℂ)) (v w : Space) :
    cov₂ H v w = ∑ a, ∑ b, (v a * w b) • H a b := by
  have h : cov H v = ∑ a, v a • H a := cov_apply H v
  rw [cov₂_apply,h,map_sum,_root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,_root_.smul_apply,cov_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_smul _ _ _

/-- The frame fields are the combinations of the coordinate fields with these coefficients. -/
theorem value_sum (F : FrameField) (t : ℝ) (u : Graph η) (x : Space) :
    F.value G t u x = ∑ V, (F.coeff G V (t,x) : ℂ) • V.value u x := by
  have hz (z : ℂ) : ((0:ℝ):ℂ) • z = 0 := by rw [Complex.ofReal_zero,zero_smul]
  have hd (v : Space) : differential (Graph.position u) x v =
      ∑ a, (v a : ℂ) • (Graph.position u).gradient x a := by
    refine (cov_apply _ v).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [Complex.real_smul,smul_eq_mul]
  have hs (v w : Space) : cov₂ (Graph.hessian u x) v w =
      ∑ a, ∑ b, ((v a * w b : ℝ) : ℂ) • Graph.hessian u x a b := by
    refine (cov₂_sum _ v w).trans (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_)
    rw [Complex.real_smul,smul_eq_mul]
  rw [sum_fields]
  cases F with
  | normal => simp [coeff,value,PathField.value]
  | first i =>
    simp only [coeff,value,PathField.value,Pi.zero_apply,hz,Finset.sum_const_zero,zero_add,add_zero]
    exact hd _
  | partials i k =>
    simp only [coeff,value,PathField.value,Pi.zero_apply,hz,Finset.sum_const_zero,zero_add,add_zero]
    rw [Finset.sum_eq_single i,Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  | hessian i k =>
    simp only [coeff,value,PathField.value,Pi.zero_apply,hz,zero_add]
    have h : leafHessian (fun y => G.leaf (t,y)) u x (G.e i (t,x)) (G.e k (t,x)) =
        cov₂ (Graph.hessian u x) (G.e i (t,x)) (G.e k (t,x)) -
          differential (Graph.position u) x (G.frameConnection i k (t,x)) := rfl
    rw [h,hs,hd]
    simp only [Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]
    ring
  | second i k =>
    simp only [coeff,value,PathField.value,Pi.zero_apply,hz,zero_add]
    rw [hs,hd,add_comm]

end FrameField

namespace Slab

variable {S Λ : ℝ} (G : Slab S Λ) (L : ℝ) {η : Ioc (0:ℝ) 1}

/-- Continuous coefficients on the closed slab are bounded on the cylinder. -/
theorem bounded_coefficient {c : Point 3 → ℝ} (hc : ContinuousOn c (strip 0 S)) :
    MemLp (fun p => (c p : ℂ)) ⊤ (G.volumeOn (cylinder S L)) := by
  have hs : cylinder S L ⊆ strip 0 S := prod_mono Subset.rfl (subset_univ _)
  have hm : ContinuousOn (fun p => (c p : ℂ)) (cylinder S L) :=
    Complex.continuous_ofReal.comp_continuousOn (hc.mono hs)
  have ha : G.volumeOn (cylinder S L) ≪ volume.restrict (cylinder S L) :=
    withDensity_absolutelyContinuous _ _
  obtain ⟨C,hC⟩ := (cylinder_compact S L).exists_bound_of_continuousOn hm
  exact memLp_top_of_bound ((hm.aestronglyMeasurable (cylinder_measurable S L)).mono_ac ha) C
    (ha.ae_le (ae_restrict_of_forall_mem (cylinder_measurable S L) hC))

/-- The bounded complex linear map of the paths into `L²(D,dℳ)` that gives a frame field. -/
def frameMap (F : FrameField) : C(Icc 0 S, Graph η) →L[ℂ] Lp ℂ 2 (G.volumeOn (cylinder S L)) :=
  G.combine L (fun V : PathField => V) fun V p => (F.coeff G V p : ℂ)

theorem frameMap_ae (F : FrameField) (z : C(Icc 0 S, Graph η)) :
    G.frameMap L F z =ᵐ[G.volumeOn (cylinder S L)]
      fun p => ∑ V, (F.coeff G V p : ℂ) • G.restriction L V z p :=
  combination_ae _ (fun V => G.bounded_coefficient L (F.coeff_continuous G V)) z

/-- The time slices are the frame fields of the path on the slices. -/
theorem frameMap_slices (F : FrameField) (z : C(Icc 0 S, Graph η)) :
    ∀ᵐ t ∂stripTime 0 S, (fun x => G.frameMap L F z (t,x)) =ᵐ[volume.restrict (cube L)]
      F.value G t (z (clamp G.lt t)) := by
  filter_upwards [G.slices_of_ae L (G.frameMap_ae L F z),
    ae_all_iff.mpr fun V => G.restriction_slices L V z] with t h₁ h₂
  filter_upwards [h₁,ae_all_iff.mpr h₂] with x k₁ k₂
  rw [k₁,F.value_sum]
  exact Finset.sum_congr rfl fun V _ => congrArg ((F.coeff G V (t,x) : ℂ) • ·) (k₂ V)

end Slab

end Curvature.ProductSlab.Impulse
