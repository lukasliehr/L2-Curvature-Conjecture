import Curvature.Coulomb.TimeRecord.Input
import Curvature.Coulomb.TimeRecord.LeafSolution
import Curvature.Strategy.Selected.LabelMap
import Curvature.Terminal.PotentialAgreement

/-!
# The slice-normalized potential in general labels

For `st:fd198-1:time-record`. In the labels the metric, the frame and the lowered spatial connection
satisfy the hypotheses of the normalized potential on a framed window. Each independent entry has
exactly one solution in the homogeneous energy space at every time and a smooth representative
whose gradient is a smooth path in all `H^m`. The label map is an étale embedding of the closed
product and an isometry on every leaf, so these representatives are the slice-normalized potential
of the slab, smooth up to both caps.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb Curvature.Elliptic.WindowEnergy
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint ChartSmooth)
open Coulomb.Window (FramedFields MetricPath Represents WeakPoisson frameCurl)
open Elliptic.WindowEnergy (Energy)
open Harmonic (X)
open LowReference (ClassN LeafPoisson epsilon_alternating leafPoisson_iff slice_smooth smooth_iff
  smooth_metric window)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Labels (framed scalar_of_labels)
open Sobolev (classicalGradient)
open Strategy (IsInverse Pair Slab pairing)
open Strategy.NormalGraph (metricArray parametrization)
open Terminal (curl_label labelCurl leafLabel leafLabel_metric)

local notation "S₃" => 𝓘(ℝ,X)
local notation "A₄" => 𝓡∂ 4

theorem label_form {a : ℝ} (B : Framed a) (z : ChartPoint) (u v : X) :
    u.ofLp ⬝ᵥ metricArray B z.1 z.2 *ᵥ v.ofLp = B.g z u v := by
  rw [LowReference.metric_sum B]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

namespace TimeInput

variable {a Λ ν : ℝ} {B : Framed a} (h : TimeInput B Λ ν)
include h

theorem metric_path : MetricPath 0 a Λ⁻¹ Λ (metricArray B) where
  lower := inv_pos.mpr (zero_lt_one.trans_le h.one_le)
  order := (inv_le_one_of_one_le₀ h.one_le).trans h.one_le
  smooth t ht := slice_smooth (smooth_metric B) ht
  symm t ht x := by
    ext p q
    exact B.symmetric (t,x) ⟨ht,mem_univ _⟩ _ _
  bounds t ht x v := by
    rw [label_form B (t,x) v v]
    exact h.comparison (t,x) ⟨ht,mem_univ _⟩ v
  bounded := h.metric
  gradient := h.metric_gradient

/-- The lowered fields satisfy the hypotheses of the normalized potential on `[0,a]`. -/
theorem framed_fields : FramedFields 0 a Λ⁻¹ Λ (metricArray B)
    (fun j t x => (B.e j.succ (t,x)).2)
    (fun l t x => Matrix.of fun α β => B.conn l.succ α β (t,x)) where
  metric := h.metric_path
  smooth_frame j _ ht := slice_smooth (h.column_class j).bounded.smooth ht
  orthonormal t ht x j l :=
    (label_form B (t,x) _ _).trans (B.spatial_ortho ⟨ht,mem_univ _⟩ j l)
  smooth_entry l α β _ ht := slice_smooth (h.conn_class l α β).smooth ht
  frame j := (h.column_class j).bounded.path
  frame_gradient j := (h.column_class j).gradient.path
  entry l α β := (h.conn_class l α β).path

omit h in
theorem label_source {t : ℝ} (ht : t ∈ Icc 0 a) (x : X) (p : Fin 3 × Pair) :
    labelCurl B p (t,x) = frameCurl (fun j t x => (B.e j.succ (t,x)).2)
      (fun l t x => B.conn l.succ p.2.val.1 p.2.val.2 (t,x)) p.1 t x := by
  rw [labelCurl,frameCurl]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [epsilon_alternating]
  refine congrArg _ ?_
  have hz : (t,x) ∈ slab a := ⟨ht,mem_univ _⟩
  change fderivWithin ℝ (B.pairs (l,p.2)) (slab a) (t,x) (B.e j.succ (t,x)) = _
  rw [B.e_succ hz j]
  exact Terminal.leaf_fderiv B (B.pairs_smooth _) ht x _

theorem leaf_weak {t : ℝ} (ht : t ∈ Icc 0 a) {f u : X → ℝ} :
    LeafPoisson B t f u ↔ ∃ w : Energy, w.value =ᵐ[volume] u ∧
      WeakPoisson (metricArray B t) f w := by
  rw [leafPoisson_iff B ht]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [h.metric_path.weak_iff ht]
  rfl

/-- The solution of one independent entry in the labels, its uniqueness at each time and its smooth
representative. -/
theorem entry_potential (p : Fin 3 × Pair) : ∃ u : ChartPoint → ℝ, ClassN 0 a u ∧
    ∀ t ∈ Icc 0 a, LeafPoisson B t (fun x => labelCurl B p (t,x)) (fun x => u (t,x)) ∧
      ∀ w : X → ℝ, LeafPoisson B t (fun x => labelCurl B p (t,x)) w →
        w =ᵐ[volume] fun x => u (t,x) := by
  obtain ⟨w,h₁,h₂,h₃,h₄⟩ := Coulomb.Window.normalized_potential h.framed_fields B.length.le p.1
    p.2.val.1 p.2.val.2
  choose! u hu using fun t ht => (h₂ t ht).1.exists
  have hR : Represents 0 a w u := hu
  have hs := ((h₄ B.length).2.2 u hR).1
  have hf {t : ℝ} (ht : t ∈ Icc 0 a) : (fun x : X => labelCurl B p (t,x)) = _ :=
    funext fun x => label_source ht x p
  refine ⟨fun z => u z.1 z.2,ClassN.of_gradient B.length ((smooth_iff B.length).mpr hs)
    (fun t ht => (Lp.memLp (w t).value).ae_eq (hu t ht).2.symm) (fun m => ?_),fun t ht =>
      ⟨(h.leaf_weak ht).mpr ⟨w t,(hu t ht).2.symm,?_⟩,fun v hv => ?_⟩⟩
  · obtain ⟨G,hG,he⟩ := h₃.gradient m
    exact ⟨G,hG,fun t ht => (he t ht).trans (h₃.gradient_ae hR ht).symm⟩
  · rw [hf ht]
    exact (h₁ t ht).1
  · obtain ⟨v',hv',hw⟩ := (h.leaf_weak ht).mp hv
    rw [hf ht] at hw
    rw [(h₁ t ht).2.1 v' hw] at hv'
    exact hv'.symm.trans (hu t ht).2.symm

end TimeInput

section Labels

universe u
variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
  {Λ ν : ℝ} (h : TimeInput (framed P S.setting) Λ ν)
include h

/-- The slice-normalized potential of the slab exists, is smooth up to both caps, and its entries in
the labels are fields of the class `𝒩`. -/
theorem exists_label_potential : ∃ (V : Fin 3 × Pair → S.M → ℝ) (u : Fin 3 × Pair → ChartPoint → ℝ),
    S.SmoothPotential V ∧ (∀ p, ClassN 0 S.τ (u p)) ∧ ∀ p, ∀ z ∈ slab S.τ, V p (F z) = u p z := by
  choose u hN hu using h.entry_potential
  let V : Fin 3 × Pair → S.M → ℝ := fun p y => u p (S.t y,(parametrization P).label y)
  have hV (p : Fin 3 × Pair) (z : ChartPoint) (hz : z ∈ slab S.τ) : V p (F z) = u p z := by
    have h₁ : S.t (F z) = z.1 := (parametrization P).level z.1 hz.1 z.2
    have h₂ : (parametrization P).label (F z) = z.2 :=
      congrArg Prod.snd ((parametrization P).homeo.symm_apply_apply (⟨z.1,hz.1⟩,z.2))
    exact congrArg (u p) (Prod.ext h₁ h₂)
  refine ⟨V,u,⟨fun s hs p => ?_,fun p => scalar_of_labels P
    (Optical.Lapse.chart_slab (hN p).bounded.smooth) (hV p)⟩,hN,hV⟩
  have hz (x : X) : ((s:ℝ),x) ∈ slab S.τ := ⟨s.property,mem_univ _⟩
  have hc : MetricWeights.Comparable ((framed P S.setting).leafMetric s) Λ :=
    fun x v => h.comparison ((s:ℝ),x) (hz x) v
  have h₁ : (fun x => S.curlA p (leafLabel S P s x).val) =
      fun x : X => labelCurl (framed P S.setting) p ((s:ℝ),x) :=
    funext fun x => (curl_label S P p (hz x)).symm
  have h₂ : (fun x => V p (leafLabel S P s x).val) = fun x : X => u p ((s:ℝ),x) :=
    funext fun x => hV p ((s:ℝ),x) (hz x)
  have hs' : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ fun y : S.Leaf s => V p y.val := by
    have h₃ := (contMDiff_iff_contDiff.mpr (slice_smooth (hN p).bounded.smooth s.property)).comp
      (leafLabel S P s).symm.contMDiff
    refine h₃.congr fun y => ?_
    have h₄ := congrFun h₂ ((leafLabel S P s).symm y)
    rwa [(leafLabel S P s).apply_symm_apply] at h₄
  refine inverse_of_labels (S.riemannian s) (leafLabel S P s) h.one_le hc s.property
    (leafLabel_metric S P s) hs' ?_ ?_
  · rw [h₁,h₂]
    exact (hu p s s.property).1
  · rw [h₁,h₂]
    exact (hu p s s.property).2

end Labels

end Curvature.Coulomb.TimeRecord
