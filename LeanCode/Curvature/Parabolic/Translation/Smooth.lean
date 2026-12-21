import Curvature.Parabolic.Translation.Action
import Curvature.Parabolic.Composition.Jet.Scalar

/-!
# Smooth translations of the actual data

A finite differentiability assertion costs one available Sobolev
order per derivative. This avoids an additional topology on the
intersection of all orders. The final statement accepts precisely
a compatible realization of the family in each integer order.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace Real BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic.Translation
open Sobolev (Domain Hs axis)
open Mixed (unitIndex)
local notation "X" => Domain 2
local notation "rep" => Hs.realRepresentative

variable {s t : ℝ} {d : ℕ}

def evaluate (hs : 1 < s) (x : X) : H s →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    (Hs.representativeMap (by norm_num; assumption))

theorem ext (hs : 1 < s) (f g : H s) (h : ∀ x, evaluate hs x f = evaluate hs x g) : f = g := by
  have hs₀ : 0 ≤ s := by linarith
  have hp : ((2:ℕ):ℝ)/2 < s := by norm_num; assumption
  apply Hs.realPhysical_injective hs₀
  exact Lp.ext (((Hs.realRepresentative_ae hp f hs₀).symm.trans
    (.of_forall h)).trans (Hs.realRepresentative_ae hp g hs₀))

def derivative (s t : ℝ) (hst : s+1 ≤ t) (i : Fin 2) : H t →L[ℝ] H s :=
  realPartialOf s t (unitIndex i) ℝ (by simpa [unitIndex] using hst)

theorem derivative_value (hs : 1 < s) (hst : s+1 ≤ t) (i : Fin 2) (f : H t) (x : X) :
    rep (derivative s t hst i f) x = fderiv ℝ (rep f) x (axis i) := by
  rw [derivative,realPartialOf_value (by norm_num; assumption),axis_directions]
  rfl

theorem derivative_lower (hst : s+1 ≤ t) (i : Fin 2) (f : H t) :
    realLower (show s ≤ t-1 by linarith) 2 ℝ (derivative (t-1) t (by linarith) i f) =
      derivative s t hst i f := by
  unfold derivative realPartialOf
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,realLower_trans]

theorem line (hs : 1 < s) (hst : s+1 ≤ t) (f : H t) (i : Fin 2) (x : X) :
    HasDerivAt (fun r : ℝ => realTranslate s (x+r • axis i) ℝ
      (realLower (show s ≤ t by linarith) 2 ℝ f))
      (realTranslate s x ℝ (derivative s t hst i f)) 0 := by
  have hp : ((2:ℕ):ℝ)/2 < s := by norm_num; assumption
  let v := fun r : ℝ => realTranslate s (x+r • axis i) ℝ (derivative s t hst i f)
  have hc : Continuous v := (continuous s _).comp (continuous_const.add
    (continuous_id.smul continuous_const))
  have he : realTranslate s x ℝ (derivative s t hst i f) = v 0 := by simp [v]
  rw [he]
  refine separated_derivative (evaluate hs) (ext hs) hc ?_ 0
  intro y r
  change HasDerivAt (fun u : ℝ => rep (realTranslate s (x+u • axis i) ℝ
    (realLower _ 2 ℝ f)) y) (rep (v r) y) r
  unfold v
  simp_rw [value hp,realLower_value hp,derivative_value hs]
  have hh : ContDiff ℝ 1 (rep f) :=
    Hs.realRepresentative_contDiff (k := 1) (by norm_num; linarith) f
  have hd : HasDerivAt (fun u : ℝ => y+(x+u • axis i)) (axis i) r := by
    simpa only [one_smul] using (((hasDerivAt_id' r).smul_const (axis i)).const_add x).const_add y
  exact ((hh.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r hd

variable {U : Set (Domain d)}

private theorem compose {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {U : Set C} (T : X → A → B) (hT : Continuous (fun z : X × A => T z.1 z.2))
    {f : C × X → A} (hf : ContinuousOn f (U ×ˢ univ)) :
    ContinuousOn (fun z : C × X => T z.2 (f z)) (U ×ˢ univ) :=
  hT.comp_continuousOn (continuousOn_snd.prodMk hf)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000 in
theorem finite (hs : 1 < s) (ho : IsOpen U) (n : ℕ)
    (ht : s ≤ t) (hn : s+(n:ℝ) ≤ t) {f : Domain d → H t} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ n (fun z : Domain d × X => realTranslate s z.2 ℝ (realLower ht 2 ℝ (f z.1)))
      (U ×ˢ univ) := by
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    have hc : ContinuousOn (fun z : Domain d × X => realLower ht 2 ℝ (f z.1))
        (U ×ˢ univ) := (realLower ht 2 ℝ).continuous.comp_continuousOn
          (hf.continuousOn.comp continuousOn_fst fun _ h => h.1)
    exact compose (A := H s) (B := H s) (C := Domain d) (U := U)
      (fun h u => realTranslate s h ℝ u) (joint (d := 2) (E := ℝ) s) hc
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hu : s+1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
    let A (i : Fin d) (z : Domain d × X) :=
      realTranslate s z.2 ℝ (realLower ht 2 ℝ (fderiv ℝ f z.1 (axis i)))
    let B (i : Fin 2) (z : Domain d × X) :=
      realTranslate s z.2 ℝ (derivative s t hu i (f z.1))
    refine joint_succ (m := n) (n := 2) (E := H s) (A := A) (B := B) ho ?_ ?_ ?_ ?_
    · intro i
      exact ih (f := fun x => fderiv ℝ f x (axis i)) ht (by linarith)
        ((hf.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
          (contDiffOn_const (c := axis i)))
    · intro i
      have hh := ih (show s ≤ t-1 by linarith) (by linarith)
        ((derivative (t-1) t (by linarith) i).contDiff.comp_contDiffOn hf)
      exact hh.congr fun z _ => congrArg (realTranslate s z.2 ℝ)
        (derivative_lower hu i (f z.1)).symm
    · intro i z hz
      have hd := ((hf.contDiffAt (ho.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
      exact (realTranslate s z.2 ℝ).hasFDerivAt.comp_hasDerivAt 0
        ((realLower ht 2 ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd.hasLineDerivAt (axis i)))
    · exact fun i z _ => line hs hu (f z.1) i z.2

theorem smooth (ho : IsOpen U) (j : ℕ) (hj : 4 ≤ j)
    (f : ∀ m : ℕ, Domain d → H (m:ℝ))
    (hf : ∀ m ≥ j, ContDiffOn ℝ ∞ (f m) U)
    (he : ∀ m, ∀ h : j ≤ m, ∀ p ∈ U, realLower (Nat.cast_le.mpr h) 2 ℝ (f m p) = f j p) :
    ContDiffOn ℝ ∞ (fun z : Domain d × X => realTranslate j z.2 ℝ (f j z.1)) (U ×ˢ univ) := by
  apply contDiffOn_infty.mpr
  intro n
  have h : j ≤ j+n := by omega
  have h' : (1:ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  refine (finite h' ho n (Nat.cast_le.mpr h) (by simp) (hf (j+n) h)).congr ?_
  exact fun z hz => congrArg (realTranslate j z.2 ℝ) (he _ h _ hz.1).symm

end Curvature.Parabolic.Translation
