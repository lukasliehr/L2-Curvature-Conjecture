import Curvature.Optical.SectionCurl
import Curvature.Geometry.Time.Regularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Mixed derivatives on a possibly half-open time interval

For `st:alignment:commutator` the domain of every derivative is the
actual product of the interval with the plane. The closure of its
interior contains every included endpoint, so symmetry of the
within-Hessian gives the mixed identity there directly.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SectionCurl.Commutator

open Sharp (X)
open Chart (Lin Form)

abbrev Base := ℝ × X
def strip (J : Time.Domain) : Set Base := J.carrier ×ˢ univ
def T : Base := (1,0)
def Z (u : X) : Base := (0,u)

theorem unique (J : Time.Domain) : UniqueDiffOn ℝ (strip J) :=
  J.uniqueDiff.prod uniqueDiffOn_univ

theorem dense (J : Time.Domain) : strip J ⊆ closure (interior (strip J)) := by
  rw [strip,interior_prod_eq,closure_prod_eq,interior_univ,closure_univ]
  exact prod_mono J.subset_closure_interior Subset.rfl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def D (J : Time.Domain) (v : Base) (f : Base → E) (z : Base) :=
  fderivWithin ℝ f (strip J) z v

def slice (f : Base → E) (t : ℝ) (x : X) := f (t,x)

variable {J : Time.Domain} {z : Base} {f g : Base → E}

theorem slice_smooth (hf : ContDiffOn ℝ ∞ f (strip J)) {t : ℝ} (ht : t ∈ J.carrier) :
    ContDiff ℝ ∞ (slice f t) :=
  contDiffOn_univ.mp (hf.comp (f := fun x => (t,x)) (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hx => ⟨ht,hx⟩)

theorem D_smooth (v : Base) (hf : ContDiffOn ℝ ∞ f (strip J)) :
    ContDiffOn ℝ ∞ (D J v f) (strip J) :=
  (hf.fderivWithin (unique J) (by simp)).clm_apply contDiffOn_const

theorem D_time (hf : ContDiffOn ℝ ∞ f (strip J)) (hz : z ∈ strip J) :
    HasDerivWithinAt (fun t => f (t,z.2)) (D J T f z) J.carrier z.1 := by
  have he : HasDerivAt (fun t => (t,z.2)) T z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hm : MapsTo (fun t => (t,z.2)) J.carrier (strip J) := fun _ ht => ⟨ht,mem_univ _⟩
  exact (hf.differentiableOn (by simp) _ hz).hasFDerivWithinAt.comp_hasDerivWithinAt
    z.1 he.hasDerivWithinAt hm

theorem D_space (hf : ContDiffOn ℝ ∞ f (strip J)) (hz : z ∈ strip J) (u : X) :
    D J (Z u) f z = fderiv ℝ (slice f z.1) z.2 u := by
  let L : X →L[ℝ] Base := ContinuousLinearMap.inr ℝ ℝ X
  have he : HasFDerivAt (fun x => (z.1,x)) L z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
  have hm : MapsTo (fun x => (z.1,x)) univ (strip J) := fun _ hx => ⟨hz.1,hx⟩
  have hd : HasFDerivAt (slice f z.1) ((fderivWithin ℝ f (strip J) z).comp L) z.2 :=
    ((hf.differentiableOn (by simp) _ hz).hasFDerivWithinAt.comp z.2
      he.hasFDerivWithinAt hm).hasFDerivAt univ_mem
  rw [hd.fderiv]
  rfl

theorem D_congr (v : Base) (hz : z ∈ strip J) (he : EqOn f g (strip J)) :
    D J v f z = D J v g z :=
  DFunLike.congr_fun (fderivWithin_congr he (he hz)) v

theorem D_add (v : Base) (hz : z ∈ strip J)
    (hf : ContDiffOn ℝ ∞ f (strip J)) (hg : ContDiffOn ℝ ∞ g (strip J)) :
    D J v (fun y => f y + g y) z = D J v f z + D J v g z := by
  unfold D
  rw [fderivWithin_fun_add (unique J _ hz) (hf.differentiableOn (by simp) _ hz)
    (hg.differentiableOn (by simp) _ hz),add_apply]

theorem D_sub (v : Base) (hz : z ∈ strip J)
    (hf : ContDiffOn ℝ ∞ f (strip J)) (hg : ContDiffOn ℝ ∞ g (strip J)) :
    D J v (fun y => f y - g y) z = D J v f z - D J v g z := by
  unfold D
  rw [fderivWithin_fun_sub (unique J _ hz) (hf.differentiableOn (by simp) _ hz)
    (hg.differentiableOn (by simp) _ hz),sub_apply]

theorem D_smul (v : Base) (hz : z ∈ strip J) (c : ℝ) (hf : ContDiffOn ℝ ∞ f (strip J)) :
    D J v (fun y => c • f y) z = c • D J v f z := by
  have h := (hf.differentiableOn (by simp) _ hz).hasFDerivWithinAt.const_smul c
  exact DFunLike.congr_fun (h.fderivWithin (unique J _ hz)) v

theorem D_apply (v : Base) (hz : z ∈ strip J)
    {A : Base → E →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A (strip J))
    (hf : ContDiffOn ℝ ∞ f (strip J)) :
    D J v (fun y => A y (f y)) z = D J v A z (f z) + A z (D J v f z) := by
  unfold D
  rw [fderivWithin_clm_apply (unique J _ hz) (hA.differentiableOn (by simp) _ hz)
    (hf.differentiableOn (by simp) _ hz)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_comm]

theorem D_eval (v : Base) (hz : z ∈ strip J)
    {A : Base → E →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A (strip J)) (u : E) :
    D J v (fun y => A y u) z = D J v A z u := by
  rw [D_apply v hz hA (contDiffOn_const (c := u))]
  simp only [D,fderivWithin_const_apply,zero_apply,map_zero,add_zero]

theorem D_bilinear (v : Base) (hz : z ∈ strip J) {A : Base → Form E}
    (hA : ContDiffOn ℝ ∞ A (strip J)) (hf : ContDiffOn ℝ ∞ f (strip J))
    (hg : ContDiffOn ℝ ∞ g (strip J)) :
    D J v (fun y => A y (f y) (g y)) z = D J v A z (f z) (g z) +
      A z (D J v f z) (g z) + A z (f z) (D J v g z) := by
  rw [D_apply v hz (hA.clm_apply hf) hg,D_apply v hz hA hf,add_apply]

theorem D_eval₂ (v : Base) (hz : z ∈ strip J)
    {A : Base → E →L[ℝ] E →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A (strip J)) (a b : E) :
    D J v (fun y => A y a b) z = D J v A z a b := by
  rw [D_eval v hz (hA.clm_apply contDiffOn_const) b,D_eval v hz hA a]

theorem mixed (hf : ContDiffOn ℝ ∞ f (strip J)) (hz : z ∈ strip J) (u v : Base) :
    D J u (D J v f) z = D J v (D J u f) z := by
  have hh := (hf z hz).isSymmSndFDerivWithinAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) (unique J) (dense J hz) hz
  have hd := hf.fderivWithin (unique J) (m := ∞) (by simp)
  change D J u (fun y => fderivWithin ℝ f (strip J) y v) z =
    D J v (fun y => fderivWithin ℝ f (strip J) y u) z
  rw [D_eval u hz hd v,D_eval v hz hd u]
  exact hh.eq u v

end Curvature.Optical.SectionCurl.Commutator
