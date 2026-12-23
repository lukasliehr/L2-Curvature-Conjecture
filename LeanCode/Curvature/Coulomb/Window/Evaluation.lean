import Curvature.Coulomb.Data.Family
import Curvature.Coulomb.Window.PathProducts
import Curvature.Optical.Volterra

/-!
# Joint smoothness of paths in the bounded spaces and linear equations

Used in `st:fd042-1:fermi-frame`. The evaluation at x is a bounded functional on `C_b^{r+1}` which
depends on x as a function of class `Cʳ` in the operator norm. A family that is a smooth path in
every `C_b^r` is therefore smooth on the closed slab `[a,b] × ℝ³`. For linear equations the
Volterra equivalence gives existence, smoothness and uniqueness on `[a,b]`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Coulomb.Window

open Weighted (JetIndex X degree)
open Connection
open Connection.Buffer (Cb)
open Sobolev (axis)
open Mixed (derivs unitIndex)

section Operator

variable {Y F E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of operators with a pointwise derivative that is continuous in the operator norm is
differentiable in the operator norm. -/
theorem operator_hasFDerivAt {δ : Y → F →L[ℝ] E} {D : Y → Y →L[ℝ] F →L[ℝ] E}
    (h : ∀ z u, HasFDerivAt (fun y => δ y u) ((D z).flip u) z) {x : Y}
    (hD : Tendsto (fun z => ‖D z - D x‖) (𝓝 x) (𝓝 0)) : HasFDerivAt δ (D x) x := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
  obtain ⟨ρ,hρ,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hD.eventually (gt_mem_nhds hε))
  filter_upwards [Metric.ball_mem_nhds x hρ] with z hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hm := (convex_ball x ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y => δ y u - D x y u) (f' := fun y => (D y).flip u - (D x).flip u) (C := ε * ‖u‖)
    (fun y _ => ((h y u).sub ((D x).flip u).hasFDerivAt).hasFDerivWithinAt) (fun y hy => ?_)
    (Metric.mem_ball_self hρ) hz
  · calc _ = ‖δ z u - D x z u - (δ x u - D x x u)‖ := by
          refine congrArg norm ?_
          simp only [_root_.sub_apply,map_sub]
          abel
      _ ≤ ε * ‖u‖ * ‖z - x‖ := hm
      _ = _ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h₁ : ‖D y - D x‖ ≤ ε := (hb y hy).le
    calc ‖(D y - D x) v u‖ ≤ ‖D y - D x‖ * ‖v‖ * ‖u‖ := (D y - D x).le_opNorm₂ v u
      _ ≤ ε * ‖v‖ * ‖u‖ := by gcongr
      _ = ε * ‖u‖ * ‖v‖ := by ring

theorem norm_sub_tendsto {D : Y → E} {n : ℕ∞ω} (hD : ContDiff ℝ n D) (x : Y) :
    Tendsto (fun z => ‖D z - D x‖) (𝓝 x) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (hD.continuous.tendsto x)

end Operator

section Family

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℕ → Type*}
    [∀ r, NormedAddCommGroup (F r)] [∀ r, NormedSpace ℝ (F r)] (δ : ∀ r, X → F r →L[ℝ] V)
    (d : ∀ r, Fin 3 → F (r+1) →L[ℝ] F r)

/-- The derivative of the evaluation, `y ↦ Σ yᵢ δ_x ∘ ∂ᵢ`. -/
def evaluationD (r : ℕ) (x : X) : X →L[ℝ] F (r+1) →L[ℝ] V :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : X →L[ℝ] ℝ).smulRight ((δ r x).comp (d r i))

variable {δ d}

theorem evaluationD_apply (r : ℕ) (x v : X) (u : F (r+1)) :
    evaluationD δ d r x v u = ∑ i, v i • δ r x (d r i u) := by
  simp only [evaluationD,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem evaluationD_contDiff {n : ℕ∞ω} {r : ℕ} (h : ContDiff ℝ n (δ r)) :
    ContDiff ℝ n (evaluationD δ d r) := by
  exact ContDiff.sum fun i _ => contDiff_const.smulRight (h.clm_comp contDiff_const)

variable (h₁ : ∀ r x, ‖δ r x‖ ≤ 1)
    (hd : ∀ r x u, HasFDerivAt (fun y => δ (r+1) y u) ((evaluationD δ d r x).flip u) x)
include h₁ hd

theorem evaluation_continuous (r : ℕ) : Continuous (δ (r+1)) := by
  obtain ⟨C,hC₀,hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x v u, ‖evaluationD δ d r x v u‖ ≤ C * ‖v‖ * ‖u‖ := by
    refine ⟨∑ i, ‖d r i‖,by positivity,fun x v u => ?_⟩
    rw [evaluationD_apply,Finset.sum_mul,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    have h₂ : ‖δ r x (d r i u)‖ ≤ ‖d r i‖ * ‖u‖ :=
      ((δ r x).le_of_opNorm_le (h₁ r x) _).trans ((one_mul _).trans_le ((d r i).le_opNorm u))
    calc ‖v i‖ * ‖δ r x (d r i u)‖ ≤ ‖v‖ * (‖d r i‖ * ‖u‖) :=
          mul_le_mul (PiLp.norm_apply_le v i) h₂ (norm_nonneg _) (norm_nonneg _)
      _ = ‖d r i‖ * ‖v‖ * ‖u‖ := by ring
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C,hC₀⟩) fun x y => ?_).continuous
  rw [dist_eq_norm,dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hm := (convex_univ (𝕜 := ℝ) (E := X)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y => δ (r+1) y u) (C := C * ‖u‖)
    (fun y _ => (hd r y u).hasFDerivWithinAt) (fun y _ => ?_) (mem_univ y) (mem_univ x)
  · refine hm.trans_eq ?_
    change C * ‖u‖ * ‖x - y‖ = C * ‖x - y‖ * ‖u‖
    ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    exact (hC y v u).trans_eq (by ring)

/-- An evaluation whose derivative is the evaluation of the partial derivatives depends on the
point as a function of class `Cʳ` in the operator norm. -/
theorem evaluation_contDiff (r : ℕ) : ContDiff ℝ r (δ (r+1)) := by
  induction r with
  | zero => exact contDiff_zero.mpr (evaluation_continuous h₁ hd 0)
  | succ r ih =>
    have hc : ContDiff ℝ r (evaluationD δ d (r+1)) := evaluationD_contDiff ih
    have hf (x : X) : HasFDerivAt (δ (r+1+1)) (evaluationD δ d (r+1) x) x :=
      operator_hasFDerivAt (fun z u => hd (r+1) z u) (norm_sub_tendsto hc x)
    rw [Nat.cast_succ]
    exact contDiff_succ_iff_hasFDerivAt.mpr ⟨_,hc,hf⟩

end Family

section Evaluation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The evaluation at a point. -/
def evaluation (r : ℕ) (x : X) : Cb r V →L[ℝ] V :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (Cb.read (Buffer.zero r))

theorem evaluation_apply (r : ℕ) (x : X) (u : Cb r V) : evaluation r x u = Cb.field u x := rfl

theorem evaluation_norm (r : ℕ) (x : X) : ‖(evaluation r x : Cb r V →L[ℝ] V)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact Cb.norm_le u x

private theorem unit_le (r : ℕ) (i : Fin 3) : degree (unitIndex i) + r ≤ r+1 := by
  rw [Weighted.degree_unit]
  omega

theorem evaluation_pointwise (r : ℕ) (x : X) (u : Cb (r+1) V) :
    HasFDerivAt (fun y => evaluation (r+1) y u) ((evaluationD (F := fun r => Cb r V) evaluation
      (fun r i => Cb.derivative (unit_le r i)) r x).flip u) x := by
  have h := ((Cb.regular u).differentiable (by simp) x).hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hv : ∑ i, v i • (axis i : X) = v := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    simp only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] at h
    exact h
  rw [ContinuousLinearMap.flip_apply,evaluationD_apply]
  conv_lhs => rw [← hv,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := Buffer.step (r := r+1) (α := 0) (Cb.regular u) (by simp) i x
  rw [zero_add,Mixed.derivs_zero] at hs
  rw [map_smul,evaluation_apply,Cb.derivative_field,hs]

/-- The evaluation on `C_b^{r+1}` depends on the point as a function of class `Cʳ`. -/
theorem bounded_evaluation (r : ℕ) :
    ContDiff ℝ r (evaluation (V := V) (r+1)) :=
  evaluation_contDiff (F := fun r => Cb r V) evaluation_norm evaluation_pointwise r

/-- Paths in all `C_b^r` are smooth on the closed slab. -/
theorem slab_smooth {a b : ℝ} (hab : a < b) {f : ℝ → X → V}
    (h : ∀ r, BoundedPath a b ⊤ r f) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (Icc a b ×ˢ univ) := by
  refine contDiffOn_infty.mpr fun r => ?_
  obtain ⟨F,hF,he⟩ := h (r+1)
  rw [Buffer.Path,if_neg hab.ne] at hF
  have hF' : ContDiffOn ℝ r (fun z : ℝ × X => F z.1) (Icc a b ×ˢ univ) :=
    (hF.of_le (mod_cast le_top)).comp contDiffOn_fst fun z hz => hz.1
  have hd : ContDiffOn ℝ r (fun z : ℝ × X => evaluation (V := V) (r+1) z.2)
      (Icc a b ×ˢ univ) := ((bounded_evaluation (V := V) r).comp contDiff_snd).contDiffOn
  exact (hd.clm_apply hF').congr fun z hz => (congrFun (he z.1 hz.1) z.2).symm

theorem family_smooth [CompleteSpace V] {a b : ℝ} (hab : a ≤ b) {f : ℝ → X → V}
    (h : ∀ r, BoundedPath a b ⊤ r f) : FamilySmooth a b fun z => f z.1 z.2 := by
  rcases hab.eq_or_lt with rfl | hab
  · refine familySmooth_singleton.mpr (contDiff_infty.mpr fun r => ?_)
    exact (h r).contDiff (left_mem_Icc.mpr le_rfl)
  · exact (familySmooth_iff hab).mpr ((slab_smooth_iff hab).mpr (slab_smooth hab h))

end Evaluation

section Linear

open Optical CurveIntegral

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {a b : ℝ}
    {L : ℝ → Y →L[ℝ] Y} {f : ℝ → Y}

/-- The linear equation `u' = Lu + f` with smooth data on `[a,b]`. -/
theorem linear_exists (hab : a < b) (hL : ContDiffOn ℝ ∞ L (Icc a b))
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (y : Y) : ∃ u : ℝ → Y, u a = y ∧
      ContDiffOn ℝ ∞ u (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (L t (u t) + f t) (Icc a b) t := by
  let B : Optical.Path a b (Y →L[ℝ] Y) := ⟨L ∘ Subtype.val,hL.continuousOn.restrict⟩
  let g : Optical.Path a b Y := ⟨f ∘ Subtype.val,hf.continuousOn.restrict⟩
  let q : Icc a b := ⟨a,left_mem_Icc.mpr hab.le⟩
  obtain ⟨v,⟨h₀,hd,_⟩,_⟩ := volterra_solution hab q B g y
  have heL : EqOn (extend hab.le B) L (Icc a b) := fun t ht => extend_coe hab.le B ⟨t,ht⟩
  have hef : EqOn (extend hab.le g) f (Icc a b) := fun t ht => extend_coe hab.le g ⟨t,ht⟩
  refine ⟨extend hab.le v,(extend_coe hab.le v q).trans h₀,
    (volterra_regular hab hd).2 (hL.congr heL) (hf.congr hef),fun t ht => ?_⟩
  rw [show extend hab.le v t = v ⟨t,ht⟩ from extend_coe hab.le v ⟨t,ht⟩]
  exact hd ⟨t,ht⟩

/-- Two solutions with the same initial value agree on `[a,b]`. -/
theorem linear_unique (hab : a < b) (hL : ContinuousOn L (Icc a b)) (hf : ContinuousOn f (Icc a b))
    {u v : ℝ → Y} (h₀ : u a = v a)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (L t (u t) + f t) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (L t (v t) + f t) (Icc a b) t) :
    EqOn u v (Icc a b) := by
  let B : Optical.Path a b (Y →L[ℝ] Y) := ⟨L ∘ Subtype.val,hL.restrict⟩
  let g : Optical.Path a b Y := ⟨f ∘ Subtype.val,hf.restrict⟩
  let q : Icc a b := ⟨a,left_mem_Icc.mpr hab.le⟩
  have h {w : ℝ → Y} (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (L t (w t) + f t) (Icc a b) t) :
      ∃ W : Optical.Path a b Y, (∀ t : Icc a b, W t = w t) ∧
        (∀ t : Icc a b, HasDerivWithinAt (extend hab.le W) (B t (W t) + g t) (Icc a b) t) := by
    have hc : ContinuousOn w (Icc a b) := fun t ht => (hw t ht).continuousWithinAt
    let W : Optical.Path a b Y := ⟨w ∘ Subtype.val,hc.restrict⟩
    have heW : EqOn (extend hab.le W) w (Icc a b) := fun t ht => extend_coe hab.le W ⟨t,ht⟩
    exact ⟨W,fun _ => rfl,fun t => (hw _ t.property).congr_of_mem heW t.property⟩
  obtain ⟨W,hW,hWd⟩ := h hu
  obtain ⟨Z,hZ,hZd⟩ := h hv
  have he := (volterra_solution hab q B g (v a)).unique
    ⟨(hW q).trans h₀,hWd,(volterra_regular hab hWd).1⟩
    ⟨hZ q,hZd,(volterra_regular hab hZd).1⟩
  intro t ht
  rw [← hW ⟨t,ht⟩,← hZ ⟨t,ht⟩,he]

end Linear
end Curvature.Coulomb.Window
