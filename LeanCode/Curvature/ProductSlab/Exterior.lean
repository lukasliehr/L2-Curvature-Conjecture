import Curvature.ProductSlab.Lengths
import Curvature.ProductSlab.Coordinates
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scalars with compact differential support on a product

For `st:fd156-1:restriction` and `st:fd156-1:cap-balance`. A smooth scalar on `J × ℝ³` is the
restriction of a function on `J × ℝ³ ⊆ ℝ × ℝ³` with local open extensions. If its full differential
has compact support, then it is a single constant outside a ball, uniformly in time, since the
exterior of a box is covered by convex half spaces which meet each other.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (Test differentialSupport)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.Slab (side)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {J : Time.Domain} {f : J × Space → ℝ}

open Classical in
/-- The extension of a function on `J × ℝ³` by zero to all times. -/
def ext (f : J × Space → ℝ) (z : Event) : ℝ :=
  if h : z.1 ∈ J.carrier then f (⟨z.1,h⟩,z.2) else 0

theorem ext_incl (f : J × Space → ℝ) (q : J × Space) : ext f (incl q) = f q :=
  dif_pos q.1.property

/-- A smooth scalar on the product has local open extensions in `ℝ × ℝ³`. -/
theorem ext_smooth (hf : SmoothScalar A f) : Optical.Slab.Smooth J.carrier (ext f) := by
  intro z hz
  let a : J × Space := (⟨z.1,hz.1⟩,z.2)
  have ha : incl a = z := rfl
  obtain ⟨τ,U,hU⟩ := hf a a (mem_extChartAt_source a)
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (J.preferred a.1).open_source
  have hs (q : J × Space) : q ∈ (extChartAt A a).source ↔ (incl q).1 ∈ V := by
    rw [mem_source,← he]
    rfl
  refine Optical.Slab.germ_iff.mpr ⟨fwd a ⁻¹' U ∩ Prod.fst ⁻¹' V,τ ∘ fwd a,
    (hU.isOpen.preimage (fwd_smooth a).continuous).inter (hV.preimage continuous_fst),
    ⟨?_,(hs a).mp (mem_extChartAt_source a)⟩,
    hU.smooth.comp (fwd_smooth a).contDiffOn fun _ h => h.1,?_⟩
  · rw [mem_preimage,← ha,← chart_apply (mem_extChartAt_source a)]
    exact hU.mem
  · rintro y ⟨hy,hyU,hyV⟩
    let q : J × Space := (⟨y.1,hy.1⟩,y.2)
    have hq : q ∈ (extChartAt A a).source := (hs q).mpr hyV
    have hc : extChartAt A a q = fwd a y := chart_apply hq
    have h := hU.agrees q hq (by rw [hc]; exact hyU)
    rw [hc] at h
    exact h.trans (ext_incl f q).symm

/-- Where the differential vanishes the extension has zero derivative. -/
theorem ext_deriv_zero (hf : SmoothScalar A f) {q : J × Space} (h : mvfderiv A f q = 0) :
    HasFDerivWithinAt (ext f) (0 : Event →L[ℝ] ℝ) (side J.carrier Space) (incl q) := by
  have hd := ((ext_smooth hf (incl q) (incl_mem q)).regular (incl_mem q)).differentiableWithinAt
    (by simp)
  have he : ext f ∘ (incl : J × Space → Event) = f := funext (ext_incl f)
  have hm := (has_deriv hd).mfderiv
  rw [he] at hm
  have hz : fderivWithin ℝ (ext f) (side J.carrier Space) (incl q) = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u,rfl⟩ := (incl_invertible q).surjective v
    exact (DFunLike.congr_fun hm u).symm.trans (DFunLike.congr_fun h u)
  rw [← hz]
  exact hd.hasFDerivWithinAt

/-- On a convex set of positions on which the differential vanishes the scalar is constant. -/
theorem constant_convex (hf : SmoothScalar A f) {H : Set Space} (hH : Convex ℝ H)
    (h : ∀ q : J × Space, q.2 ∈ H → mvfderiv A f q = 0) {p q : J × Space} (hp : p.2 ∈ H)
    (hq : q.2 ∈ H) : f p = f q := by
  have hc : Convex ℝ (J.carrier ×ˢ H) := J.connected.convex.prod hH
  have hs : J.carrier ×ˢ H ⊆ side J.carrier Space := prod_mono_right (subset_univ _)
  have hd (z : Event) (hz : z ∈ J.carrier ×ˢ H) :
      HasFDerivWithinAt (ext f) (0 : Event →L[ℝ] ℝ) (J.carrier ×ˢ H) z :=
    (ext_deriv_zero hf (h (⟨z.1,hz.1⟩,z.2) hz.2)).mono hs
  have he := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hd (fun _ _ => by simp)
    (show incl q ∈ J.carrier ×ˢ H from ⟨q.1.property,hq⟩)
    (show incl p ∈ J.carrier ×ˢ H from ⟨p.1.property,hp⟩)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero,ext_incl,ext_incl] at he
  exact he

/-- A test is a single constant outside a ball, and its differential vanishes there. -/
theorem test_exterior (hf : Test A f) : ∃ c R : ℝ, 0 < R ∧ ∀ q : J × Space, R < ‖q.2‖ →
    f q = c ∧ q ∉ differentialSupport A f := by
  obtain ⟨B,hB⟩ := (hf.compact.image continuous_snd).isBounded.exists_norm_le
  let b := max B 1
  have hb : 0 < b := one_pos.trans_le (le_max_right _ _)
  have hz (q : J × Space) (hq : b < ‖q.2‖) : q ∉ differentialSupport A f := fun hs =>
    absurd ((hB q.2 ⟨q,hs,rfl⟩).trans (le_max_left _ _)) (not_le.mpr hq)
  let H (i : Fin 3) (s : ℝ) : Set Space := {x | b < s * x i}
  have hH (i : Fin 3) (s : ℝ) : Convex ℝ (H i s) :=
    convex_halfSpace_gt ⟨fun x y => by simp [mul_add],fun r x => by simp [mul_left_comm]⟩ b
  have hn (i : Fin 3) {s : ℝ} (hs : |s| = 1) {x : Space} (hx : x ∈ H i s) : b < ‖x‖ := by
    refine (lt_of_lt_of_le hx (le_abs_self _)).trans_le ?_
    rw [abs_mul,hs,one_mul]
    exact PiLp.norm_apply_le x i
  have hd (i : Fin 3) {s : ℝ} (hs : |s| = 1) {p q : J × Space} (hp : p.2 ∈ H i s)
      (hq : q.2 ∈ H i s) : f p = f q :=
    constant_convex hf.smooth (hH i s) (fun q hq => by
      exact Atoms.derivative_zero (hz q (hn i hs hq))) hp hq
  obtain ⟨r⟩ : Nonempty J := J.nontrivial.nonempty.to_subtype
  let c : Space := WithLp.toLp 2 fun _ => b + 1
  refine ⟨f (r,c),2 * b,by positivity,fun q hq => ⟨?_,hz q (by linarith)⟩⟩
  obtain ⟨i,hi⟩ : ∃ i, b < |q.2 i| := by
    by_contra! hc
    have h₁ : ‖q.2‖ ^ 2 ≤ 3 * b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2).trans_eq ?_
      simp
    nlinarith [norm_nonneg q.2]
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
  obtain ⟨s,hs,hx⟩ : ∃ s : ℝ, |s| = 1 ∧ b < s * q.2 i := by
    rcases le_total 0 (q.2 i) with h | h
    · exact ⟨1,abs_one,by rwa [one_mul,← abs_of_nonneg h]⟩
    · exact ⟨-1,by simp,by rwa [neg_one_mul,← abs_of_nonpos h]⟩
  have hs' : s * s = 1 := by rw [← abs_mul_abs_self s,hs,one_mul]
  let p : Space := WithLp.toLp 2 fun k => if k = i then s * (b + 1) else b + 1
  have hp₁ : p ∈ H i s := by
    change b < s * (if i = i then s * (b + 1) else b + 1)
    rw [if_pos rfl,← mul_assoc,hs']
    linarith
  have hp₂ : p ∈ H j 1 := by
    change b < 1 * (if j = i then s * (b + 1) else b + 1)
    rw [if_neg hj]
    linarith
  have hc : c ∈ H j 1 := by
    change b < 1 * (b + 1)
    linarith
  exact (hd i hs (p := q) (q := (r,p)) hx hp₁).trans (hd j abs_one (p := (r,p)) (q := (r,c)) hp₂ hc)

end Curvature.ProductSlab
