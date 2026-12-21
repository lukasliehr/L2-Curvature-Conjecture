import Curvature.Registration.TerminalMargin.Domains
import Curvature.Measure.Coarea.Background.Interval

/-!
# Monotonicity and the images of closed columns

For `st:registration:comparison-margin:terminal`, take increments
on the entire vertical segment in the enlarged parameter set. The
bound on their size will also be used for `st:fd188-1:strip`.
-/

open Filter Set Metric
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.TerminalMargin

open Harmonic (X)
open Temporal (Model)

structure Columns (p : CapParameters) (h : Model → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ h (p.Eplus p.b₀)
  unique : UniqueDiffOn ℝ (p.Eplus p.b₀)
  germ : ∀ z ∈ p.Eplus p.b₀, Coarea.ExtendsAt ∞ (p.Eplus p.b₀) z h
  cap : ∀ x : X, ‖x‖ < p.R → h (0,x) = 0
  vertical : ∀ z ∈ p.Eplus p.b₀, fderivWithin ℝ h (p.Eplus p.b₀) z (1,0) ∈ Ioc 0 3

def graph (h : Model → ℝ) (z : Model) : Model := (h z,z.2)

def strip (p : CapParameters) (h : Model → ℝ) : Set Model :=
  {z | ‖z.2‖ ≤ p.r₀ p.b₀ ∧ z.1 ∈ Icc (h (p.b₀,z.2)) 0}

namespace Columns

variable {p : CapParameters} {h : Model → ℝ} (H : Columns p h)
    {x : X} {u v s : ℝ} {z : Model}

include H

theorem vertical_deriv (hu : (u,x) ∈ p.Eplus p.b₀) (hv : (v,x) ∈ p.Eplus p.b₀)
    (hs : s ∈ Icc u v) :
    HasDerivWithinAt (fun t => h (t,x)) (fderivWithin ℝ h (p.Eplus p.b₀) (s,x) (1,0))
      (Icc u v) s := by
  have hm := p.segment hu hv
  have hd := H.smooth.differentiableOn (by simp) _ (hm hs)
  exact hd.hasFDerivWithinAt.comp_hasDerivWithinAt s
    (((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)).hasDerivWithinAt) hm

theorem increment (hu : (u,x) ∈ p.Eplus p.b₀) (hv : (v,x) ∈ p.Eplus p.b₀) (huv : u < v) :
    h (v,x) - h (u,x) ∈ Ioc 0 (3*(v-u)) := by
  have hc : ContinuousOn (fun s => h (s,x)) (Icc u v) :=
    H.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (p.segment hu hv)
  have hd (s) (hs : s ∈ Ioo u v) := (H.vertical_deriv hu hv (Ioo_subset_Icc_self hs)).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨s,hs,he⟩ := Coarea.mean_value huv hc
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
  rw [he,(hd s hs).deriv,mul_comm (v-u)]
  have hh := H.vertical _ (p.segment hu hv (Ioo_subset_Icc_self hs))
  exact ⟨mul_pos hh.1 (sub_pos.mpr huv),mul_le_mul_of_nonneg_right hh.2 (sub_nonneg.mpr huv.le)⟩

theorem increasing (hu : (u,x) ∈ p.Eplus p.b₀) (hv : (v,x) ∈ p.Eplus p.b₀) :
    StrictMonoOn (fun s => h (s,x)) (Icc u v) :=
  fun _ hs _ ht hst => sub_pos.mp (H.increment (p.segment hu hv hs) (p.segment hu hv ht) hst).1

theorem injective : InjOn (graph h) (p.Eplus p.b₀) := by
  rintro ⟨u,x⟩ hu ⟨v,y⟩ hv he
  have hxy : x = y := congrArg Prod.snd he
  subst y
  have hh : h (u,x) = h (v,x) := congrArg Prod.fst he
  rcases lt_trichotomy u v with hlt|rfl|hlt
  · exact False.elim ((sub_pos.mp (H.increment hu hv hlt).1).ne hh)
  · rfl
  · exact False.elim ((sub_pos.mp (H.increment hv hu hlt).1).ne hh.symm)

theorem retained_top (hx : ‖x‖ ≤ p.r₀ p.b₀) : h (0,x) = 0 := by
  have hs : (0,x) ∈ p.Eplus p.b₀ := p.retained_large hx (right_mem_Icc.mpr p.b₀_neg.le)
  exact H.cap x (by simpa [CapParameters.r] using hs.2)

theorem lower (hx : ‖x‖ ≤ p.r₀ p.b₀) :
    h (p.b₀,x) ∈ Ico (3*p.b₀) 0 := by
  have hi := H.increment (p.retained_large hx (left_mem_Icc.mpr p.b₀_neg.le))
    (p.retained_large hx (right_mem_Icc.mpr p.b₀_neg.le)) p.b₀_neg
  rw [H.retained_top hx] at hi
  exact ⟨by linarith [hi.2],by linarith [hi.1]⟩

theorem range_eq (hx : ‖x‖ ≤ p.r₀ p.b₀) :
    (fun s => h (s,x)) '' Icc p.b₀ 0 = Icc (h (p.b₀,x)) 0 := by
  have hc : ContinuousOn (fun s => h (s,x)) (Icc p.b₀ 0) :=
    H.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => p.retained_large hx hs)
  have hm := H.increasing (p.retained_large hx (left_mem_Icc.mpr p.b₀_neg.le))
    (p.retained_large hx (right_mem_Icc.mpr p.b₀_neg.le))
  rw [hc.image_Icc_of_monotoneOn p.b₀_neg.le hm.monotoneOn,H.retained_top hx]

theorem column (hx : ‖x‖ ≤ p.r₀ p.b₀) :
    (fun s => graph h (s,x)) '' Icc p.b₀ 0 = Icc (h (p.b₀,x)) 0 ×ˢ {x} := by
  rw [← H.range_eq hx]
  ext ⟨r,y⟩
  constructor
  · rintro ⟨s,hs,he⟩
    exact ⟨⟨s,hs,congrArg Prod.fst he⟩,(congrArg Prod.snd he).symm⟩
  · rintro ⟨⟨s,hs,he⟩,hy⟩
    exact ⟨s,hs,Prod.ext he (show y = x from hy).symm⟩

theorem strip_subset : strip p h ⊆ graph h '' p.compactDomain := by
  rintro ⟨r,x⟩ ⟨hx,hr⟩
  obtain ⟨s,hs,he⟩ := (H.range_eq hx).ge hr
  exact ⟨(s,x),p.margin_subset (p.comparison_subset (p.retained hx hs)),Prod.ext he rfl⟩

end Columns
end Curvature.Registration.TerminalMargin
