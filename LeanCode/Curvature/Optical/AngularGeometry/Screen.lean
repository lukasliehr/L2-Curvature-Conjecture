import Curvature.Optical.AngularGeometry.Coefficients
import Curvature.Optical.AngularGeometry.Tensor

/-!
# Projected derivatives of screen tensors

The definitions of `st:fm114-1:geometry` at every rank. A screen tensor field is given
by its projected extension. Both `D^P` and the angular derivative `𝔡` differentiate the
extension and project all slots. The full angular derivative differs from `𝔡` by one
normal term for each slot.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin slotAction slotAction_apply)
open Function (update)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (P : LocalOptics V Θ) {q : V × Θ} (ϑ : Θ)
    {r s : ℕ}

/-- The projected extension of a covariant tensor field. -/
def bar (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) : V [×r]→L[ℝ] ℝ := pull (P.proj q) (F q)

/-- The projected covariant derivative `D^P_X F`. -/
def DP (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) (X : V) : V [×r]→L[ℝ] ℝ :=
  pull (P.proj q) (P.toLocalMetric.covT (P.bar F) q X)

/-- The projected angular derivative `𝔡F` into the fixed fibre. -/
def dang (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) : V [×r]→L[ℝ] ℝ :=
  pull (P.proj q) (dot ϑ (P.bar F) q)

/-- A smooth covariant screen tensor field, written in its projected extension. -/
structure Screen (F : V × Θ → V [×r]→L[ℝ] ℝ) : Prop where
  smooth : P.Smooth F
  bar_eq : ∀ q ∈ P.R, P.bar F q = F q

/-- The projected derivative of a screen vector field. -/
def DV (Y : V × Θ → V) (q : V × Θ) (X : V) : V := P.proj q (P.cov Y q X)

/-- The projected angular derivative of a screen vector field. -/
def dangV (Y : V × Θ → V) (q : V × Θ) : V := P.proj q (dot ϑ Y q)

/-- The metric dual of a covector. -/
def sharp (q : V × Θ) (a : V →L[ℝ] ℝ) : V := (P.g q.1).inverse a

variable {P} {F : V × Θ → V [×r]→L[ℝ] ℝ}

theorem bar_apply (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) (m : Fin r → V) :
    P.bar F q m = F q (fun i => P.proj q (m i)) := rfl

theorem DP_eq (hF : P.Screen F) (hq : q ∈ P.R) (X : V) :
    P.DP F q X = pull (P.proj q) (P.toLocalMetric.covT F q X) := by
  rw [DP,LocalMetric.covT_congr hF.bar_eq hq]

theorem dang_eq (hF : P.Screen F) (hq : q ∈ P.R) :
    P.dang ϑ F q = pull (P.proj q) (dot ϑ F q) := by
  rw [dang,Patch.dot_congr ϑ hF.bar_eq hq]

theorem DP_add (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) (X Y : V) :
    P.DP F q (X+Y) = P.DP F q X + P.DP F q Y := by
  ext m
  simp only [DP,pull_apply,map_add,add_apply]

theorem DP_smul (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) (c : ℝ) (X : V) :
    P.DP F q (c•X) = c • P.DP F q X := by
  ext m
  simp only [DP,pull_apply,map_smul,smul_apply]

theorem bar_congr {F' : V × Θ → V [×r]→L[ℝ] ℝ} (h : EqOn F F' P.R) :
    EqOn (P.bar F) (P.bar F') P.R := fun q hq => congrArg (pull (P.proj q)) (h hq)

theorem DP_congr {F' : V × Θ → V [×r]→L[ℝ] ℝ} (h : EqOn F F' P.R) (hq : q ∈ P.R) (X : V) :
    P.DP F q X = P.DP F' q X := by
  rw [DP,DP,LocalMetric.covT_congr (bar_congr h) hq]

theorem dang_congr {F' : V × Θ → V [×r]→L[ℝ] ℝ} (h : EqOn F F' P.R) (hq : q ∈ P.R) :
    P.dang ϑ F q = P.dang ϑ F' q := by
  rw [dang,dang,Patch.dot_congr ϑ (bar_congr h) hq]

/-- On screen vectors `𝔡F` is the derivative with the arguments held fixed. -/
theorem dang_screen (hF : P.Screen F) (hq : q ∈ P.R) {m : Fin r → V}
    (hm : ∀ i, P.proj q (m i) = m i) : P.dang ϑ F q m = dot ϑ (fun q => F q m) q := by
  rw [Patch.dot_eval_const ϑ hF.smooth hq,dang_eq ϑ hF hq,pull_eq _ hm]

variable [CompleteSpace V]

theorem proj_proj (hq : q ∈ P.R) (X : V) : P.proj q (P.proj q X) = P.proj q X :=
  (laws hq).proj_proj X
theorem proj_N (hq : q ∈ P.R) : P.proj q (P.N q) = 0 := (laws hq).proj_N
theorem proj_T (hq : q ∈ P.R) : P.proj q (P.T q.1) = 0 := (laws hq).proj_T
theorem proj_L (hq : q ∈ P.R) : P.proj q (P.L q) = 0 := by
  rw [← jet_L]
  exact (laws hq).proj_L

namespace Screen

omit [CompleteSpace V] in
/-- A screen tensor only sees the projections of its slots. -/
theorem congr (hF : P.Screen F) (hq : q ∈ P.R) {m m' : Fin r → V}
    (h : ∀ i, P.proj q (m i) = P.proj q (m' i)) : F q m = F q m' := by
  rw [← hF.bar_eq q hq,bar_apply,bar_apply,funext h]

theorem proj (hF : P.Screen F) (hq : q ∈ P.R) (m : Fin r → V) :
    F q (fun i => P.proj q (m i)) = F q m := hF.congr hq fun i => proj_proj hq (m i)

omit [CompleteSpace V] in
theorem zero (hF : P.Screen F) (hq : q ∈ P.R) (m : Fin r → V) (i : Fin r) {X : V}
    (hX : P.proj q X = 0) : F q (update m i X) = 0 := by
  rw [hF.congr hq (m' := update m i 0) fun j => ?_,update_zero]
  by_cases hj : j = i
  · subst hj; simp [hX]
  · simp [hj]

theorem update_proj (hF : P.Screen F) (hq : q ∈ P.R) (m : Fin r → V) (i : Fin r) (X : V) :
    F q (update m i (P.proj q X)) = F q (update m i X) := by
  refine hF.congr hq fun j => ?_
  by_cases hj : j = i
  · subst hj; simp [proj_proj hq]
  · simp [hj]

end Screen

theorem Screen.of_smooth (hF : P.Smooth F) : P.Screen (P.bar F) where
  smooth := Patch.Smooth.pull smooth_proj hF
  bar_eq q hq := ContinuousMultilinearMap.ext fun m => by
    simp only [bar,pull_apply,proj_proj hq]

theorem Screen.dang (hF : P.Screen F) : P.Screen (P.dang ϑ F) where
  smooth := Patch.Smooth.pull smooth_proj ((Patch.Smooth.pull smooth_proj hF.smooth).dot ϑ)
  bar_eq q hq := ContinuousMultilinearMap.ext fun m => by
    simp only [bar,LocalOptics.dang,pull_apply,proj_proj hq]

theorem Screen.DP (hF : P.Screen F) {X : V × Θ → V} (hX : P.Smooth X) :
    P.Screen (fun q => P.DP F q (X q)) where
  smooth := Patch.Smooth.pull smooth_proj ((LocalMetric.smooth_covT (P := P.toLocalMetric)
    (Patch.Smooth.pull smooth_proj hF.smooth)).apply hX)
  bar_eq q hq := ContinuousMultilinearMap.ext fun m => by
    simp only [bar,LocalOptics.DP,pull_apply,proj_proj hq]

/-- The full angular derivative has one normal term for each slot. -/
theorem dot_split (hF : P.Screen F) (hq : q ∈ P.R) (m : Fin r → V) :
    dot ϑ F q m = P.dang ϑ F q m - ∑ i, P.g q.1 (m i) (P.N q) * F q (update m i (P.W ϑ q)) := by
  have hp (i : Fin r) : P.Smooth (fun q => P.proj q (m i)) := smooth_proj.at (m i)
  have h := Patch.dot_eval ϑ hF.smooth hp hq
  have he : dot ϑ (fun q => F q (fun i => P.proj q (m i))) q = dot ϑ F q m := by
    rw [← Patch.dot_eval_const ϑ hF.smooth hq m]
    exact Patch.dot_congr ϑ (fun w hw => hF.proj hw m) hq
  rw [he] at h
  rw [h,dang_eq ϑ hF hq,pull_apply,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Patch.dot_at ϑ smooth_proj hq,dot_proj ϑ hq,sub_eq_add_neg,← neg_smul,
    ContinuousMultilinearMap.map_update_add,ContinuousMultilinearMap.map_update_smul,
    ContinuousMultilinearMap.map_update_smul,hF.zero hq _ i (proj_N hq),smul_zero,zero_add,
    smul_eq_mul,neg_mul]
  congr 2
  refine hF.congr hq fun j => ?_
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj,proj_proj hq]

/-- A normal slot of the angular derivative. -/
theorem dot_normal (hF : P.Screen F) (hq : q ∈ P.R) (m : Fin r → V) (i : Fin r) :
    dot ϑ F q (update m i (P.N q)) = -F q (update m i (P.W ϑ q)) := by
  have hz : P.dang ϑ F q (update m i (P.N q)) = 0 := (hF.dang ϑ).zero hq m i (proj_N hq)
  rw [dot_split ϑ hF hq,hz,zero_sub,Finset.sum_eq_single i]
  · simp [show P.g q.1 (P.N q) (P.N q) = 1 from (laws hq).NN]
  · intro j _ hj
    rw [Function.update_comm hj.symm,hF.zero hq _ i (proj_N hq),mul_zero]
  · simp

/-! ### Product rules -/

omit [CompleteSpace V] in
theorem dang_add {G : V × Θ → V [×r]→L[ℝ] ℝ} (hF : P.Screen F) (hG : P.Screen G) (hq : q ∈ P.R) :
    P.dang ϑ (fun q => F q + G q) q = P.dang ϑ F q + P.dang ϑ G q := by
  have h : P.Screen (fun q => F q + G q) := ⟨hF.smooth.add hG.smooth,fun q hq => by
    rw [← hF.bar_eq q hq,← hG.bar_eq q hq]
    ext m
    simp [bar,pull_apply]⟩
  rw [dang_eq ϑ h hq,dang_eq ϑ hF hq,dang_eq ϑ hG hq,Patch.dot_add ϑ hF.smooth hG.smooth hq]
  rfl

omit [CompleteSpace V] in
theorem dang_smul {a : V × Θ → ℝ} (ha : P.Smooth a) (hF : P.Screen F) (hq : q ∈ P.R) :
    P.dang ϑ (fun q => a q • F q) q = dot ϑ a q • F q + a q • P.dang ϑ F q := by
  have h : P.Screen (fun q => a q • F q) := ⟨ha.smul hF.smooth,fun q hq => by
    conv_rhs => rw [← hF.bar_eq q hq]
    rfl⟩
  rw [dang_eq ϑ h hq,dang_eq ϑ hF hq,Patch.dot_smul ϑ ha hF.smooth hq]
  conv_rhs => rw [← hF.bar_eq q hq]
  rfl

theorem Screen.tprod {G : V × Θ → V [×s]→L[ℝ] ℝ} (hF : P.Screen F) (hG : P.Screen G) :
    P.Screen (fun q => tprod (F q) (G q)) where
  smooth := (tprodL V r s).isBoundedBilinearMap.contDiff.comp_contDiffOn
    (hF.smooth.prodMk hG.smooth)
  bar_eq q hq := ContinuousMultilinearMap.ext fun m => by
    rw [bar_apply,tprod_apply,tprod_apply,← hF.proj hq,← hG.proj hq]
    simp only [proj_proj hq]
    rw [hF.proj hq (fun i => m (Fin.castAdd s i)),hG.proj hq (fun i => m (Fin.natAdd r i))]

/-- The angular product rule for tensors of arbitrary ranks. -/
theorem dang_tprod {G : V × Θ → V [×s]→L[ℝ] ℝ} (hF : P.Screen F) (hG : P.Screen G)
    (hq : q ∈ P.R) : P.dang ϑ (fun q => tprod (F q) (G q)) q =
      tprod (P.dang ϑ F q) (G q) + tprod (F q) (P.dang ϑ G q) := by
  rw [dang_eq ϑ (hF.tprod hG) hq,dang_eq ϑ hF hq,dang_eq ϑ hG hq]
  ext m
  have hc (k) (H : V × Θ → V [×k]→L[ℝ] ℝ) (hH : P.Smooth H) (y : Fin k → V) :
      P.Smooth (fun q => H q y) := hH.eval (Y := fun i _ => y i) fun i => .const (y i)
  have h := Patch.dot_mul ϑ (hc _ F hF.smooth fun i => P.proj q (m (Fin.castAdd s i)))
    (hc _ G hG.smooth fun i => P.proj q (m (Fin.natAdd r i))) hq
  rw [Patch.dot_eval_const ϑ hF.smooth hq,Patch.dot_eval_const ϑ hG.smooth hq] at h
  rw [pull_apply,← Patch.dot_eval_const ϑ (hF.tprod hG).smooth hq]
  simp only [add_apply,tprod_apply,pull_apply]
  rw [← hF.proj hq (fun i => m (Fin.castAdd s i)),← hG.proj hq (fun i => m (Fin.natAdd r i))]
  exact h

end Curvature.Optical.AngularGeometry.LocalOptics
