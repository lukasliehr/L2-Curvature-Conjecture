import Curvature.Parabolic.Graph.Identities.Coordinates

/-!
# The inverse time and its differential

Lemma 20.16(b). Use the scalar implicit graph with unknown time
on the entire open product. Injectivity identifies each local
solution with the same inverse time on the image.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph
open Sobolev (Domain axis sum_coord_axis)

def residual (f : Label → ℝ) (z : Ambient × ℝ) :=
  f (z.2,horizontal z.1) - vertical z.1

variable {J : Set ℝ} {f : Label → ℝ} {w : Label}

theorem residual_Φ (f : Label → ℝ) (w : Label) : residual f (Φ f w,w.1) = 0 := by
  simp [residual]

theorem residual_time (f : Label → ℝ) (w : Label) :
    deriv (fun s => residual f (Φ f w,s)) w.1 = speed f w := by
  simp only [residual,horizontal_Φ]
  exact deriv_sub_const _

theorem residual_zero {x : Ambient} {t : ℝ} (h : residual f (x,t) = 0) :
    Φ f (t,horizontal x) = x := by
  have he : f (t,horizontal x) = vertical x := sub_eq_zero.mp h
  change point (horizontal x) (f (t,horizontal x)) = x
  rw [he,point_split]

namespace Rising
variable (h : Rising J f)
include h

theorem smooth_residual : ContDiffOn ℝ ∞ (residual f) (univ ×ˢ J) :=
  (h.smooth.comp (contDiffOn_snd.prodMk
    (horizontal.contDiff.comp_contDiffOn contDiffOn_fst)) (fun _ hz => ⟨hz.2,mem_univ _⟩)).sub
    (vertical.contDiff.comp_contDiffOn contDiffOn_fst)

theorem residual_derivative (hw : w ∈ strip J) (v : Ambient) :
    fderiv ℝ (fun x => residual f (x,w.1)) (Φ f w) v = -⟪q (slope f w),v⟫ := by
  have hd := ((h.spatial.contDiff_slice hw.1).differentiable one_ne_zero
    (horizontal (Φ f w))).hasFDerivAt
  have hh := (hd.comp (Φ f w) horizontal.hasFDerivAt).sub vertical.hasFDerivAt
  have he : (fun x => residual f (x,w.1)) =
      ((fun y => f (w.1,y)) ∘ horizontal - ⇑vertical) := rfl
  rw [he,hh.fderiv,sub_apply,ContinuousLinearMap.comp_apply,horizontal_Φ,
    h.spatial.differential hw.1,q_pair,neg_sub]

theorem local_labels (hw : w ∈ strip J) :
    ∃ U : Set Ambient, IsOpen U ∧ Φ f w ∈ U ∧ U ⊆ image J f ∧
      ContDiffOn ℝ ∞ (labels J f) U ∧
      ∀ v, fderiv ℝ (fun x => (labels J f x).1) (Φ f w) v =
        (speed f w)⁻¹ * ⟪q (slope f w),v⟫ := by
  have h₀ : (Φ f w,w.1) ∈ (univ : Set Ambient) ×ˢ J := ⟨mem_univ _,hw.1⟩
  have hd : _root_.deriv (fun s => residual f (Φ f w,s)) w.1 ≠ 0 :=
    (residual_time f w).trans_ne (h.positive w hw).ne'
  obtain ⟨U,V,φ,ho,hx,_,_,hs,hm,hc,_,he,_,hD⟩ :=
    Initial.scalar_implicit (isOpen_univ.prod h.open_set) h.smooth_residual h₀
      (residual_Φ f w) hd
  have hφ (x : Ambient) (hu : x ∈ U) :
      (φ x,horizontal x) ∈ strip J ∧ Φ f (φ x,horizontal x) = x :=
    ⟨⟨(hs (show (x,φ x) ∈ U ×ˢ V from ⟨hu,hm hu⟩)).2,mem_univ _⟩,
      residual_zero ((he x hu (φ x) (hm hu)).mpr rfl)⟩
  have hl : EqOn (labels J f) (fun x => (φ x,horizontal x)) U := by
    intro x hu
    obtain ⟨ha,hb⟩ := hφ x hu
    exact (congrArg (labels J f) hb.symm).trans (h.time.labels_left h.positive ha)
  refine ⟨U,ho,hx,fun x hu => ⟨_,(hφ x hu).1,(hφ x hu).2⟩,
    (hc.prodMk horizontal.contDiff.contDiffOn).congr hl,?_⟩
  have hall : (fun x => (labels J f x).1) =ᶠ[𝓝 (Φ f w)] φ :=
    (ho.eventually_mem hx).mono fun _ hu => congrArg Prod.fst (hl hu)
  intro v
  rw [hall.fderiv_eq,hD,smul_apply,residual_time,h.residual_derivative hw,
    smul_eq_mul,neg_mul_neg]

theorem open_image : IsOpen (image J f) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨_,ho,hx,hs,_⟩ := h.local_labels hw
  exact Filter.mem_of_superset (ho.mem_nhds hx) hs

theorem smooth_labels : ContDiffOn ℝ ∞ (labels J f) (image J f) := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨_,ho,hx,_,hc,_⟩ := h.local_labels hw
  exact (hc.contDiffAt (ho.mem_nhds hx)).contDiffWithinAt

theorem smooth_phase (c : ℝ) : ContDiffOn ℝ ∞ (phase c J f) (image J f) :=
  contDiffOn_const.add h.smooth_labels.fst

theorem derivative_phase (c : ℝ) (hw : w ∈ strip J) (v : Ambient) :
    fderiv ℝ (phase c J f) (Φ f w) v =
      (speed f w)⁻¹ * ⟪q (slope f w),v⟫ := by
  obtain ⟨_,_,_,_,_,hd⟩ := h.local_labels hw
  unfold phase
  rw [fderiv_const_add]
  exact hd v

end Rising
end Curvature.Parabolic.Graph
