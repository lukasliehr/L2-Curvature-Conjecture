import Curvature.Initial.ForcedStrip

/-!
# Common angular neighbourhoods for regular levels

Lemma 49.10 (`st:fe062-1:strip-level`). Great circles stay in the
joint interior on a single product of a ball and an interval. The
metric trace is taken in fixed coordinates to avoid differentiating
a direction-dependent choice of horizontal frame.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form coord)
open Sobolev (axis)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {U : Set Ambient} {J : Set ℝ}

theorem Datum.common_region (H : Datum T CL ε g k F) (d : Direction w)
    (hx : x ∈ F.inside w) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (-r) r, ball x r ⊆ F.inside (d.arc t) := by
  let L : Ambient × ℝ → Ambient × Sphere := fun p => (p.1,d.arc p.2)
  have hc : Continuous L := continuous_fst.prodMk (d.arc_continuous.comp continuous_snd)
  have h₀ : (x,(0:ℝ)) ∈ L ⁻¹' F.interiorSet := by
    change x ∈ F.inside (d.arc 0)
    rwa [d.arc_zero]
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (H.inverse.open_interior.preimage hc) _ h₀
  refine ⟨r,hr,fun t ht y hy => hb (a := (y,t)) ?_⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨hy,by rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr ht⟩

namespace JointRegular
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Sphere → Ambient → E}

theorem along_arc (hA : JointRegular F A) (d : Direction w)
    (ho : IsOpen U) (hj : IsOpen J) (hu : ∀ t ∈ J, U ⊆ F.inside (d.arc t)) :
    ContDiffOn ℝ ∞ (fun p : Ambient × ℝ => A (d.arc p.2) p.1) (U ×ˢ J) := by
  let L : Ambient × ℝ → Ambient × Ambient := fun p => (p.1,(d.arc p.2).val)
  have hc : ContDiff ℝ ∞ L := contDiff_fst.prodMk (d.arc_smooth.comp contDiff_snd)
  intro p hp
  obtain ⟨O,v,hO,hpO,hv,he⟩ := hA (d.arc p.2) p.1 (hu p.2 hp.2 hp.1).1
  have hh := (hv.contDiffAt (hO.mem_nhds hpO)).comp p hc.contDiffAt
  apply ContDiffAt.contDiffWithinAt
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [(ho.prod hj).mem_nhds hp,
      hc.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hpO)]
    with q hq hq' using (he _ _ (hu _ hq.2 hq.1).1 hq').symm

theorem sum {ι : Type*} [Fintype ι] {B : ι → Sphere → Ambient → E}
    (h : ∀ i, JointRegular F (B i)) :
    JointRegular F (fun w x => ∑ i, B i w x) := by
  intro w x hx
  choose O v ho hxO hv he using fun i => h i w x hx
  refine ⟨⋂ i, O i,fun z => ∑ i, v i z,isOpen_iInter_of_finite ho,
    mem_iInter.mpr hxO,ContDiffOn.sum fun i _ => (hv i).mono (iInter_subset _ i),?_⟩
  exact fun z y hy hz => Finset.sum_congr rfl fun i _ => he i z y hy (mem_iInter.mp hz i)

end JointRegular

namespace Phase
variable (F : Phase) (g : Field) (w : Sphere) (x : Ambient)

def projectionCLM : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient - ((form (g x)).flip (F.N g w x)).smulRight (F.N g w x)

def vectorDCLM (V : Ambient → Ambient) : Ambient →L[ℝ] Ambient :=
  fderivWithin ℝ V (F.S w) x + (Chart.christoffel (field g) x).flip (V x)

def shapeCLM : Ambient →L[ℝ] Ambient :=
  (F.projectionCLM g w x).comp
    ((F.vectorDCLM g w x (F.N g w)).comp (F.projectionCLM g w x))

def thetaForm : Chart.Form Ambient :=
  (form (g x)).bilinearComp ((F.vectorDCLM g w x (F.N g w)).comp
    (F.projectionCLM g w x)) (F.projectionCLM g w x)

theorem projectionCLM_apply (v : Ambient) :
    F.projectionCLM g w x v = F.projection g w x v := rfl

theorem vectorDCLM_apply (V : Ambient → Ambient) (v : Ambient) :
    F.vectorDCLM g w x V v = F.vectorD g w V x v := rfl

theorem shapeCLM_apply (v : Ambient) :
    F.shapeCLM g w x v = F.shape g w x v := rfl

theorem thetaForm_apply (u v : Ambient) :
    F.thetaForm g w x u v = F.theta g w x u v := rfl

end Phase

variable (h : S2 F) (H : S1 CL ε g k)
include h H

theorem S2.joint_shape (v : Ambient) : JointRegular F (fun w x => F.shape g w x v) :=
  (h.joint_vectorDP H v).sub
    ((((H.joint_form F).apply (h.joint_vectorDP H v)).apply (h.joint_N H)).smul
      (h.joint_N H))

theorem S2.joint_alpha : JointRegular F (F.alpha g) :=
  ((h.joint_N H).differential.apply (h.joint_N H)).add
    (((H.joint_connection F).apply (h.joint_N H)).apply (h.joint_N H))

theorem S2.joint_grad_a : JointRegular F (fun w => F.gradScalar g w (F.a g w)) :=
  (H.joint_inverse F).apply (h.joint_a H).differential

theorem S2.joint_q : JointRegular F (F.q g) :=
  ((H.joint_form F).apply (h.joint_N H)).apply (h.joint_grad_a H)

theorem S2.joint_dP_a : JointRegular F (fun w => F.dP g w (F.a g w)) :=
  (h.joint_grad_a H).sub
    ((((H.joint_form F).apply (h.joint_grad_a H)).apply (h.joint_N H)).smul (h.joint_N H))

theorem S2.joint_H : JointRegular F (F.H g) := by
  have he : F.H g = fun w x => ∑ i, ∑ j, (g x)⁻¹ i j * F.theta g w x (axis i) (axis j) :=
    funext fun w => funext fun x => frame_form (H.data.positive x) (F.thetaForm g w x)
  rw [he]
  refine JointRegular.sum fun i => JointRegular.sum fun j => ?_
  have hi : JointRegular F (fun _ x => (g x)⁻¹ i j) :=
    JointRegular.fixed ((coord i j).contDiff.comp
      (Parabolic.Graph.inverse_smooth H.data.metric H.data.positive))
  exact hi.smul (h.joint_theta H (axis i) (axis j))

end Curvature.Initial.ForcedStrip
