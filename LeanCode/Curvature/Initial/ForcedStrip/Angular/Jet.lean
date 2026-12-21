import Curvature.Initial.ForcedStrip.Cap

/-!
# Calculus of two angular derivatives

For `st:initial-angular:variations` and
`st:initial-angular:normalization-lemma`, record value and both ordinary
derivatives at zero. Equality on a neighbourhood suffices throughout.
The middle term of each bilinear product appears with coefficient two.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Jet (f : ℝ → E) (u v z : E) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  value : f 0 = u
  first : HasDerivAt f v 0
  second : HasDerivAt (deriv f) z 0

namespace Jet

variable {f h : ℝ → E} {u v z a b c : E}

theorem of_smooth (hf : ContDiffAt ℝ ∞ f 0) :
    Jet f (f 0) (iteratedDeriv 1 f 0) (iteratedDeriv 2 f 0) := by
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  refine ⟨hf,rfl,(hf.differentiableAt (by simp)).hasDerivAt,?_⟩
  have hh : ContDiffAt ℝ ∞ (deriv f) 0 :=
    (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const
  exact (hh.differentiableAt (by simp)).hasDerivAt

theorem eq (hf : Jet f u v z) (hh : Jet h a b c) (he : f =ᶠ[𝓝 0] h) :
    v = b ∧ z = c :=
  ⟨hf.first.deriv.symm.trans (he.deriv_eq.trans hh.first.deriv),
   hf.second.deriv.symm.trans (he.deriv.deriv_eq.trans hh.second.deriv)⟩

theorem local_diff (hf : Jet f u v z) : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t :=
  ((hf.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
    fun _ ht => ht.differentiableAt one_ne_zero

theorem const (a : E) : Jet (fun _ => a) a 0 0 :=
  ⟨contDiffAt_const,rfl,hasDerivAt_const _ _,by simp; exact hasDerivAt_const _ _⟩

theorem add (hf : Jet f u v z) (hh : Jet h a b c) :
    Jet (fun t => f t + h t) (u+a) (v+b) (z+c) := by
  refine ⟨hf.smooth.add hh.smooth,congrArg₂ (·+·) hf.value hh.value,hf.first.add hh.first,?_⟩
  refine (hf.second.add hh.second).congr_of_eventuallyEq ?_
  filter_upwards [hf.local_diff,hh.local_diff] with t ht ht' using deriv_add ht ht'

theorem sub (hf : Jet f u v z) (hh : Jet h a b c) :
    Jet (fun t => f t - h t) (u-a) (v-b) (z-c) := by
  refine ⟨hf.smooth.sub hh.smooth,congrArg₂ (·-·) hf.value hh.value,hf.first.sub hh.first,?_⟩
  refine (hf.second.sub hh.second).congr_of_eventuallyEq ?_
  filter_upwards [hf.local_diff,hh.local_diff] with t ht ht' using deriv_sub ht ht'

theorem apply {L : ℝ → E →L[ℝ] G} {A B C : E →L[ℝ] G}
    (hL : Jet L A B C) (hf : Jet f u v z) :
    Jet (fun t => L t (f t)) (A u) (B u + A v) (C u + (2:ℝ) • B v + A z) := by
  refine ⟨hL.smooth.clm_apply hf.smooth,by rw [hL.value,hf.value],?_,?_⟩
  · simpa only [hL.value,hf.value] using hL.first.clm_apply hf.first
  · have hd := (hL.second.clm_apply hf.first).add (hL.first.clm_apply hf.second)
    rw [hL.first.deriv,hf.first.deriv,hL.value,hf.value,
      show C u + B v + (B v + A z) = C u + (2:ℝ) • B v + A z by rw [two_smul]; abel] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hL.local_diff,hf.local_diff] with t ht ht' using deriv_clm_apply ht ht'

theorem linear (hf : Jet f u v z) (L : E →L[ℝ] G) :
    Jet (fun t => L (f t)) (L u) (L v) (L z) := by
  simpa using (const L).apply hf

theorem bilinear {j : ℝ → G} {r s p : G}
    (hf : Jet f u v z) (hj : Jet j r s p) (L : E →L[ℝ] G →L[ℝ] V) :
    Jet (fun t => L (f t) (j t)) (L u r) (L v r + L u s)
      (L z r + (2:ℝ) • L v s + L u p) :=
  (hf.linear L).apply hj

theorem smul {r : ℝ → ℝ} {a b c : ℝ} (hr : Jet r a b c) (hf : Jet f u v z) :
    Jet (fun t => r t • f t) (a • u) (b • u + a • v)
      (c • u + (2*b) • v + a • z) := by
  rw [mul_smul]
  exact hr.bilinear hf (ContinuousLinearMap.lsmul ℝ (E := E) ℝ)

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℝ → E} {u v z : ι → E}
    (hf : ∀ i, Jet (f i) (u i) (v i) (z i)) :
    Jet (fun t => ∑ i, f i t) (∑ i, u i) (∑ i, v i) (∑ i, z i) := by
  classical
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (0:E))
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

theorem inv {r : ℝ → ℝ} {a b c : ℝ} (hr : Jet r a b c) (ha : a ≠ 0) :
    Jet (fun t => (r t)⁻¹) a⁻¹ (-(a⁻¹)^2 * b) (2 * (a⁻¹)^3 * b^2 - (a⁻¹)^2 * c) := by
  have hn : r 0 ≠ 0 := hr.value.symm ▸ ha
  have hj := Jet.of_smooth (hr.smooth.inv hn)
  let s := fun t => (r t)⁻¹
  let v := iteratedDeriv 1 s 0
  let z := iteratedDeriv 2 s 0
  change Jet s (r 0)⁻¹ v z at hj
  rw [hr.value] at hj
  have he := (hr.smul hj).eq (Jet.const 1) ((hr.first.continuousAt.eventually_ne hn).mono
    fun t ht => mul_inv_cancel₀ ht)
  simp only [smul_eq_mul] at he
  have hv : v = -(a⁻¹)^2 * b := by
    apply mul_left_cancel₀ ha
    rw [eq_neg_of_add_eq_zero_right he.1]
    field_simp
  have hz : z = 2 * (a⁻¹)^3 * b^2 - (a⁻¹)^2 * c := by
    apply mul_left_cancel₀ ha
    rw [eq_neg_of_add_eq_zero_right he.2,hv]
    field_simp
    ring
  rwa [← hv,← hz]

end Jet

variable {F : Phase} {A : Sphere → Ambient → E} {w : Sphere}
    (d : Direction w) {x : Ambient}

theorem S2.arc_inside (h : S2 F) (hx : x ∈ F.inside w) :
    ∀ᶠ t in 𝓝 (0:ℝ), x ∈ F.inside (d.arc t) := by
  have hh : (x,d.arc 0) ∈ F.interiorSet := by rw [d.arc_zero]; exact hx
  exact (continuous_const.prodMk d.arc_continuous).continuousAt.preimage_mem_nhds
    (h.open_interior.mem_nhds hh)

theorem JointRegular.jet (hA : JointRegular F A) (h : S2 F) (hx : x ∈ F.inside w) :
    Jet (fun t => A (d.arc t) x) (A w x) (F.variation w d A 1 x) (F.variation w d A 2 x) := by
  obtain ⟨O,u,ho,hxO,hu,he⟩ := hA w x hx.1
  have h₀ : (x,(d.arc 0).val) ∈ O := by rw [d.arc_zero]; exact hxO
  have hc : ContDiff ℝ ∞ (fun t => (x,(d.arc t).val)) := contDiff_const.prodMk d.arc_smooth
  have hs : ContDiffAt ℝ ∞ (fun t => A (d.arc t) x) 0 := by
    refine ((hu.contDiffAt (ho.mem_nhds h₀)).comp 0 hc.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h.arc_inside d hx,hc.continuous.continuousAt.preimage_mem_nhds
      (ho.mem_nhds h₀)] with t ht ht' using (he _ _ ht.1 ht').symm
  have hj := Jet.of_smooth hs
  rw [d.arc_zero] at hj
  rw [hA.variation_inside h d 1 hx,hA.variation_inside h d 2 hx]
  exact hj

end Curvature.Initial.ForcedStrip
