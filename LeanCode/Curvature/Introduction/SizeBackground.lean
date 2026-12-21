import Curvature.Introduction.Background
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Supplementary background for the main theorem

The five items of `st:ff001-1:background`. In particular, a derivative
obtained by extending an affine time chart can be identified with the
derivative on the closed interval, including at its terminal face.
-/

open Filter Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Introduction.SizeBackground

/-! ## Extended time endpoints -/

theorem real_inclusion (a b : ℝ) :
    ((a : EReal) ≤ b ↔ a ≤ b) ∧ ((a : EReal) = b ↔ a = b) :=
  ⟨EReal.coe_le_coe_iff,EReal.coe_eq_coe_iff⟩

theorem attained_bounds (S : Set EReal) (a : EReal) :
    (IsLeast S a → sInf S = a) ∧ (IsGreatest S a → sSup S = a) :=
  ⟨IsLeast.csInf_eq,IsGreatest.csSup_eq⟩

/-! ## Smooth germs -/

section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

theorem smooth_derivative {f : E → F} (h : ContDiffAt ℝ ∞ f x) :
    HasFDerivAt f (fderiv ℝ f x) x ∧ ContDiffAt ℝ ∞ (fderiv ℝ f) x ∧
    ∀ v, ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  exact ⟨(h.differentiableAt (by simp)).hasFDerivAt,hd,fun _ => hd.clm_apply contDiffAt_const⟩

theorem smooth_sum {ι : Type*} {f : ι → E → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∑ i ∈ s, f i y) x := ContDiffAt.sum h

theorem smooth_operations {u v : E → ℝ} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (u-v) x ∧ ContDiffAt ℝ ∞ (u*v) x ∧ ContDiffAt ℝ ∞ (-u) x ∧
    (u x ≠ 0 → ContDiffAt ℝ ∞ u⁻¹ x) :=
  ⟨hu.sub hv,hu.mul hv,hu.neg,hu.inv⟩

theorem inverse_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-(1/2:ℝ)) = (Real.sqrt a)⁻¹ ∧ 0 < Real.sqrt a ∧
    ContDiffAt ℝ ∞ Real.sqrt a ∧ ContDiffAt ℝ ∞ (fun y => (Real.sqrt y)⁻¹) a := by
  have hp := Real.sqrt_pos_of_pos ha
  have hs : ContDiffAt ℝ ∞ Real.sqrt a := Real.contDiffAt_sqrt ha.ne'
  exact ⟨by rw [Real.rpow_neg ha.le,Real.sqrt_eq_rpow],hp,hs,hs.inv hp.ne'⟩

theorem relative_continuity {f g : E → F} {S : Set E} (hf : ContDiffAt ℝ ∞ f x)
    (hx : x ∈ S) (he : g =ᶠ[𝓝[S] x] f) :
    ContinuousAt f x ∧ ContinuousWithinAt f S x ∧ ContinuousWithinAt g S x :=
  ⟨hf.continuousAt,hf.continuousAt.continuousWithinAt,
    hf.continuousAt.continuousWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)⟩

/-! ## Time lines and their restrictions -/

variable {s : ℝ}

theorem paired_path {q : ℝ → E} {v : E} {r : ℝ → F} {w : F}
    (hq : HasDerivAt q v s) (hr : HasDerivAt r w s) :
    HasDerivAt (fun t => (q t,r t)) (v,w) s := hq.prodMk hr

theorem time_lines (s c : ℝ) (z : E) :
    HasDerivAt (id : ℝ → ℝ) 1 s ∧ HasDerivAt (fun _ : ℝ => z) 0 s ∧
    HasDerivAt (fun r : ℝ => (r,z)) (1,0) s ∧
    HasDerivAt (fun r : ℝ => (c-r,z)) (-1,0) s := by
  have h := hasDerivAt_id s
  have h' := hasDerivAt_const s z
  exact ⟨h,h',paired_path h h',paired_path (h.const_sub c) h'⟩

theorem path_operations {θ : ℝ → ℝ} {a : ℝ} {q : ℝ → E} {v : E} (c : ℝ)
    (hθ : HasDerivAt θ a s) (hq : HasDerivAt q v s) :
    HasDerivAt (fun r => c-θ r) (-a) s ∧
    HasDerivAt (fun r => (θ r,q r)) (a,v) s ∧ ContinuousAt q s ∧
    ∀ U ∈ 𝓝 (q s), q ⁻¹' U ∈ 𝓝 s :=
  ⟨hθ.const_sub c,hθ.prodMk hq,hq.continuousAt,
    fun _ h => hq.continuousAt.preimage_mem_nhds h⟩

theorem path_composition {q : ℝ → E} {v : E} {f : E → F} {L : E →L[ℝ] F}
    (hq : HasDerivAt q v s) (hf : HasFDerivAt f L (q s)) :
    HasDerivAt (f ∘ q) (L v) s := hf.comp_hasDerivAt s hq

theorem restrict_derivative {a b : ℝ} {f g : ℝ → E} {v : E}
    (hs : s ∈ Icc a b) (hf : HasDerivAt f v s) (he : g =ᶠ[𝓝[Icc a b] s] f) :
    HasDerivWithinAt f v (Icc a b) s ∧ HasDerivWithinAt g v (Icc a b) s :=
  ⟨hf.hasDerivWithinAt,hf.hasDerivWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hs)⟩

theorem derivative_unique {a b : ℝ} {f : ℝ → E} {v w : E} (hab : a < b) (hs : s ∈ Icc a b)
    (hv : HasDerivWithinAt f v (Icc a b) s) (hw : HasDerivWithinAt f w (Icc a b) s) :
    v = w := (uniqueDiffOn_Icc hab s hs).eq_deriv _ hv hw

end Calculus

/-! ## Products and components -/

section Products
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem component [PreconnectedSpace X] (x : X) : connectedComponent x = univ :=
  PreconnectedSpace.connectedComponent_eq_univ x

theorem coordinates {f : X → Y × Z} (hf : Continuous f) :
    (Continuous fun x => (f x).1) ∧ (Continuous fun x => (f x).2) := ⟨hf.fst,hf.snd⟩

theorem pair {f : X → Y} {g : X → Z} (hf : Continuous f) (hg : Continuous g) :
    Continuous (id : X → X) ∧ Continuous (fun x => (f x,g x)) :=
  ⟨continuous_id,hf.prodMk hg⟩

end Products

/-! ## Matching the orders in finite sums -/

theorem partial_sums_eq {f g : ℕ → ℝ≥0∞} {m : ℕ} (he : ∀ j ≤ m, f j = g j) :
    ∑ j ∈ Finset.range (m+1), f j = ∑ j ∈ Finset.range (m+1), g j :=
  Finset.sum_congr rfl fun j hj => he j ((Background.orders m).1 j |>.mp hj)

theorem order_zero (f : ℕ → ℝ≥0∞) : ∑ j ∈ Finset.range (0+1), f j = f 0 :=
  Finset.sum_range_one f

theorem curvature_rank (j : ℕ) : 4+j = j+4 := Nat.add_comm _ _

end Curvature.Introduction.SizeBackground
