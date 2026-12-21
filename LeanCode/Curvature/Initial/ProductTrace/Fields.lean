import Curvature.Initial.ProductTrace.Slices
import Curvature.Sharp.ClassicalWeak
import Curvature.Sobolev.ThreeSmooth
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The product energy of the classical data

In `st:initial-dyadic:trace`, the norm of the full differential is the
square sum of time and both spatial partials. The differential is
used only on the open strip, and the values include the two faces.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ProductTrace
open Sobolev (L2Class Gradient HasWeakGradient classicalGradient)
open Fourier.TimeSlices (length Represents)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ × X → E}

def dt (f : ℝ × X → E) (p : ℝ × X) := deriv (fun t => f (t,p.2)) p.1

def dx (f : ℝ × X → E) (p : ℝ × X) := classicalGradient (fun y => f (p.1,y)) p.2

def diff (f : ℝ × X → E) (p : ℝ × X) : WithLp 2 (E × Gradient 2 E) :=
  WithLp.toLp 2 (dt f p,dx f p)

theorem diff_sq (f : ℝ × X → E) (p : ℝ × X) :
    ‖diff f p‖^2 = ‖dt f p‖^2 + ‖dx f p‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

theorem differential (hd : MemLp (diff f) 2 (slab a b)) :
    MemLp (dt f) 2 (slab a b) ∧ MemLp (dx f) 2 (slab a b) ∧
    (eLpNorm (diff f) 2 (slab a b)).toReal^2 =
      (eLpNorm (dt f) 2 (slab a b)).toReal^2 + (eLpNorm (dx f) 2 (slab a b)).toReal^2 := by
  have ht : MemLp (dt f) 2 (slab a b) := (WithLp.fstL 2 ℝ E (Gradient 2 E)).comp_memLp' hd
  have hx : MemLp (dx f) 2 (slab a b) := (WithLp.sndL 2 ℝ E (Gradient 2 E)).comp_memLp' hd
  refine ⟨ht,hx,?_⟩
  rw [size_sq hd,size_sq ht,size_sq hx,← integral_add
    ((memLp_two_iff_integrable_sq_norm ht.1).mp ht) ((memLp_two_iff_integrable_sq_norm hx.1).mp hx)]
  exact integral_congr_ae (.of_forall fun _ => diff_sq ..)

structure Fields (a b : ℝ) (v w : ℝ → L2Class 2 E) (q : ℝ → ℝ) : Prop where
  path : Represents a b v w v
  time : Integrable w (length a b)
  finite : Integrable q (length a b)
  space : ∀ᵐ r ∂length a b, ∃ G : L2Class 2 (Gradient 2 E),
    HasWeakGradient ⊤ (v r) G ∧ ‖v r‖^2 + ‖G‖^2 + ‖w r‖^2 = q r

theorem weak_space {r : ℝ} {v : L2Class 2 E} {G : L2Class 2 (Gradient 2 E)}
    (hc : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ)) (hr : r ∈ Icc a b)
    (hv : ⇑v =ᵐ[volume] fun y => f (r,y))
    (hG : ⇑G =ᵐ[volume] fun y => dx f (r,y)) : HasWeakGradient ⊤ v G := by
  have h : ContDiffOn ℝ 1 (fun y => f (r,y)) univ :=
    hc.comp (f := fun y => (r,y)) (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨hr,hy⟩
  refine ⟨((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun i => ?_⟩
  exact (Sharp.classical_weak (Ω := ⊤) h i).congr (ae_restrict_of_ae hv.symm)
    (ae_restrict_of_ae (hG.symm.mono fun _ he => congrArg (fun z : Gradient 2 E => z i) he))

theorem fields [FiniteDimensional ℝ E] (hab : a < b)
    (hc : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ))
    (hf : MemLp f 2 (slab a b)) (hd : MemLp (diff f) 2 (slab a b)) :
    ∃ (v w : ℝ → L2Class 2 E) (q : ℝ → ℝ), Fields a b v w q ∧
      (∀ r ∈ Icc a b, ⇑(v r) =ᵐ[volume] fun y => f (r,y)) ∧
      (∫ r, q r ∂length a b) = (eLpNorm f 2 (slab a b)).toReal^2 +
        (eLpNorm (diff f) 2 (slab a b)).toReal^2 := by
  obtain ⟨ht,hx,he⟩ := differential hd
  have hu (y : X) : ContDiffOn ℝ 1 (fun r => f (r,y)) (Icc a b) :=
    hc.comp (f := fun r => (r,y)) (contDiffOn_id.prodMk contDiffOn_const) fun _ hr => ⟨hr,trivial⟩
  obtain ⟨v,w,hp,hv,hv',hw,hv'',hw'⟩ := classical_path hab hf ht (fun y => (hu y).continuousOn)
    (fun y r hr => (((hu y).differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr)).differentiableAt
      (Icc_mem_nhds hr.1 hr.2)).hasDerivAt)
  obtain ⟨G,hG,hG',hG''⟩ := slices hx
  let q (r : ℝ) := ‖v r‖^2 + ‖G r‖^2 + ‖w r‖^2
  have iv := (memLp_two_iff_integrable_sq_norm hv'.1).mp hv'
  have ig := (memLp_two_iff_integrable_sq_norm hG.1).mp hG
  have iw := (memLp_two_iff_integrable_sq_norm hw.1).mp hw
  refine ⟨v,w,q,⟨hp,hw.integrable (by norm_num),(iv.add ig).add iw,?_⟩,hv,?_⟩
  · filter_upwards [hG',ae_restrict_mem measurableSet_Ioo] with r hg hr
    exact ⟨G r,weak_space hc (Ioo_subset_Icc_self hr) (hv r (Ioo_subset_Icc_self hr)) hg,rfl⟩
  unfold q
  have ivg : Integrable (fun r => ‖v r‖^2 + ‖G r‖^2) (length a b) := iv.add ig
  rw [integral_add ivg iw,integral_add iv ig,hv'',hG'',hw',he]
  ring

end Curvature.Initial.ProductTrace
