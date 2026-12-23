import Curvature.ProductSlab.Atoms.NullForm.Divergence
import Curvature.ProductSlab.Sources.TimeNorms

/-!
# Finite combinations with coefficients depending on the time

The passage to sums in Proposition `st:improve2B:fixed:atoms`. A coefficient `c(t)` is constant on
each leaf and commutes with the derivatives there, also for a birth cut. If `|c(t)| ≤ w`, the mixed
norms and the majorants of the null forms add up with the factors w. No regularity of the
coefficients in time is used.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Wave (Point)
open Wave.Normal

variable {S : ℝ} {α β : Type*}

/-- The field `Σ_a c_a(t)F_a`. -/
def combination (A : Finset α) (c : α → ℝ → ℝ) (F : α → Point 3 → ℂ) (p : Point 3) : ℂ :=
  ∑ a ∈ A, c a p.1 • F a p

namespace Product

variable (P : Product S)

/-- The null forms of `e_kF` and `e_lG` are bounded in the gradient dual of almost every leaf by a
function H of the time with `‖H‖_{L²(dt)} ≤ C`. One function serves all slots i, j and all compact
smooth complex tests. -/
def NullBound (k l : Fin 3) (F G : Point 3 → ℂ) (C : ℝ≥0∞) : Prop :=
  ∃ H : ℝ → ℝ, Measurable H ∧ (∀ t, 0 ≤ H t) ∧ eLpNorm H 2 (volume.restrict (Icc 0 S)) ≤ C ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ i j : Fin 3, ∀ v : Space → ℂ, ContDiff ℝ ∞ v →
      HasCompactSupport v →
      ‖∫ x, nullForm (fun m => P.d m (P.d k F)) (fun m => P.d m (P.d l G)) i j (t,x) * v x ∂P.μ t‖ₑ
        ≤ ENNReal.ofReal (H t) * P.sliceNorm 2 (P.grad fun p => v p.2) t

variable {P} {A : Finset α} {c : α → ℝ → ℝ} {F : α → Point 3 → ℂ} {w : α → ℝ}

section Derivatives

variable (hF : ∀ a, ContDiffOn ℝ ∞ (F a) (strip 0 S))
include hF

theorem d_combination {p : Point 3} (hp : p ∈ strip 0 S) (i : Fin 3) :
    P.d i (combination A c F) p = combination A c (fun a => P.d i (F a)) p := by
  have h : HasFDerivAt (fun y => ∑ a ∈ A, c a p.1 • F a (p.1,y))
      (∑ a ∈ A, c a p.1 • fderiv ℝ (fun y => F a (p.1,y)) p.2) p.2 :=
    .fun_sum fun a _ => (slice_differentiable (hF a) hp).hasFDerivAt.fun_const_smul (c a p.1)
  change fderiv ℝ (fun y => ∑ a ∈ A, c a p.1 • F a (p.1,y)) p.2 (P.e i p) = _
  rw [h.fderiv,_root_.sum_apply]
  rfl

/-- The coefficients stay outside of both derivatives, on the chosen sides of the cuts as well. -/
theorem d₂_combination {p : Point 3} (hp : p ∈ strip 0 S) (i j : Fin 3) :
    P.d i (P.d j (combination A c F)) p = combination A c (fun a => P.d i (P.d j (F a))) p :=
  (P.d_congr (fun _ hy => d_combination hF hy j) hp i).trans
    (d_combination (fun a => P.d_smooth (hF a) j) hp i)

theorem grad_combination {p : Point 3} (hp : p ∈ strip 0 S) :
    P.grad (combination A c F) p = ∑ a ∈ A, c a p.1 • P.grad (F a) p := by
  refine PiLp.ext fun i => ?_
  rw [P.grad_apply,d_combination hF hp i,WithLp.ofLp_sum,Finset.sum_apply]
  rfl

variable (hc : ∀ a ∈ A, ∀ t, |c a t| ≤ w a) {q r : ℝ≥0∞}
include hc

theorem slice_combination (hr : 1 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 S) :
    P.sliceNorm r (P.grad (combination A c F)) t ≤
      ∑ a ∈ A, ENNReal.ofReal (w a) * P.sliceNorm r (P.grad (F a)) t := by
  have he : (fun x => P.grad (combination A c F) (t,x)) =
      ∑ a ∈ A, c a t • fun x => P.grad (F a) (t,x) := by
    funext x
    rw [Finset.sum_apply]
    exact grad_combination hF ⟨ht,mem_univ x⟩
  rw [sliceNorm,he]
  refine (eLpNorm_sum_le (fun a _ => ((slice_continuous (P.grad_smooth (hF a)).continuousOn
    ht).const_smul _).aestronglyMeasurable) hr).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hc a ha t)) _

/-- The triangle inequality on each leaf and then in time. -/
theorem mixed_combination (hq : 1 ≤ q) (hr : 1 ≤ r) (hr' : r ≠ ⊤) :
    P.mixed q r (P.grad (combination A c F)) ≤
      ∑ a ∈ A, ENNReal.ofReal (w a) * P.mixed q r (P.grad (F a)) := by
  have hm (a : α) : AEMeasurable (P.sliceNorm r (P.grad (F a))) (volume.restrict (Icc 0 S)) :=
    P.sliceNorm_measurable ((P.grad_smooth (hF a)).continuousOn.aestronglyMeasurable
      (strip_measurable S)) (zero_lt_one.trans_le hr).ne' hr'
  refine (TimeNorms.mono (G := ∑ a ∈ A, fun t => ENNReal.ofReal (w a) *
    P.sliceNorm r (P.grad (F a)) t) ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)).trans
      ((eLpNorm_sum_le (fun a _ => ((hm a).const_mul _).aestronglyMeasurable) hq).trans_eq
        (Finset.sum_congr rfl fun a _ => TimeNorms.const_mul (hm a)
          (zero_lt_one.trans_le hq).ne' _))
  rw [Finset.sum_apply]
  exact slice_combination hF hc hr ht

end Derivatives

/-- The norm of the derivatives only sees the slab. -/
theorem mixed_grad_congr {F G : Point 3 → ℂ} (h : EqOn F G (strip 0 S)) (q r : ℝ≥0∞) :
    P.mixed q r (P.grad F) = P.mixed q r (P.grad G) := by
  refine eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  refine congrArg (eLpNorm · r (P.μ t)) (funext fun x => PiLp.ext fun i => ?_)
  exact P.d_congr h ⟨ht,mem_univ x⟩ i

namespace NullBound

variable {k l : Fin 3} {f g f' g' : Point 3 → ℂ} {C C' : ℝ≥0∞}

theorem mono (h : P.NullBound k l f g C) (hC : C ≤ C') : P.NullBound k l f g C' := by
  obtain ⟨H,hm,h₀,hn,hb⟩ := h
  exact ⟨H,hm,h₀,hn.trans hC,hb⟩

theorem congr (h : P.NullBound k l f g C) (hf : EqOn f f' (strip 0 S))
    (hg : EqOn g g' (strip 0 S)) : P.NullBound k l f' g' C := by
  obtain ⟨H,hm,h₀,hn,hb⟩ := h
  refine ⟨H,hm,h₀,hn,?_⟩
  have h₂ {f f' : Point 3 → ℂ} (hf : EqOn f f' (strip 0 S)) (m k : Fin 3) {p : Point 3}
      (hp : p ∈ strip 0 S) : P.d m (P.d k f) p = P.d m (P.d k f') p :=
    P.d_congr (fun _ hy => P.d_congr hf hy k) hp m
  filter_upwards [hb,ae_restrict_mem measurableSet_Icc] with t hb ht i j v hv hs
  refine Eq.trans_le (congrArg (‖·‖ₑ) (integral_congr_ae (.of_forall fun x => ?_))) (hb i j v hv hs)
  have hp : ((t,x) : Point 3) ∈ strip 0 S := ⟨ht,mem_univ x⟩
  simp only [nullForm,h₂ hf _ _ hp,h₂ hg _ _ hp]

end NullBound

/-- The pairings on a leaf converge. -/
theorem pairing_integrable {f g : Point 3 → ℂ} (hf : ContDiffOn ℝ ∞ f (strip 0 S))
    (hg : ContDiffOn ℝ ∞ g (strip 0 S)) (k l i j : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 S)
    {v : Space → ℂ} (hv : Continuous v) (hs : HasCompactSupport v) :
    Integrable (fun x => nullForm (fun m => P.d m (P.d k f)) (fun m => P.d m (P.d l g)) i j (t,x) *
      v x) (P.μ t) := by
  haveI := P.slice_locallyFinite ht
  have h₂ {f : Point 3 → ℂ} (hf : ContDiffOn ℝ ∞ f (strip 0 S)) (a b : Fin 3) :
      Continuous fun x : Space => P.d a (P.d b f) (t,x) :=
    slice_continuous (P.d_smooth (P.d_smooth hf b) a).continuousOn ht
  exact ((((h₂ hf i k).mul (h₂ hg j l)).sub ((h₂ hf j k).mul (h₂ hg i l))).mul
    hv).integrable_of_hasCompactSupport hs.mul_left

theorem sum_mul_sub_sum (A : Finset α) (B : Finset β) (c : α → ℝ) (e : β → ℝ) (x x' : α → ℂ)
    (y y' : β → ℂ) : (∑ a ∈ A, c a • x a) * (∑ b ∈ B, e b • y b) -
      (∑ a ∈ A, c a • x' a) * (∑ b ∈ B, e b • y' b) =
        ∑ z ∈ A ×ˢ B, (c z.1 * e z.2) • (x z.1 * y z.2 - x' z.1 * y' z.2) := by
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Finset.sum_product',← Finset.sum_product',
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [smul_mul_smul_comm,smul_mul_smul_comm,smul_sub]

section Pairs

variable {B : Finset β} {G : β → Point 3 → ℂ} {e : β → ℝ → ℝ}
    (hF : ∀ a, ContDiffOn ℝ ∞ (F a) (strip 0 S)) (hG : ∀ b, ContDiffOn ℝ ∞ (G b) (strip 0 S))
include hF hG

theorem nullForm_combination (k l i j : Fin 3) {p : Point 3} (hp : p ∈ strip 0 S) :
    nullForm (fun m => P.d m (P.d k (combination A c F)))
        (fun m => P.d m (P.d l (combination B e G))) i j p =
      ∑ x ∈ A ×ˢ B, (c x.1 p.1 * e x.2 p.1) • nullForm (fun m => P.d m (P.d k (F x.1)))
        (fun m => P.d m (P.d l (G x.2))) i j p := by
  rw [nullForm,d₂_combination hF hp i k,d₂_combination hG hp j l,d₂_combination hF hp j k,
    d₂_combination hG hp i l]
  exact sum_mul_sub_sum A B (c · p.1) (e · p.1) (fun a => P.d i (P.d k (F a)) p)
    (fun a => P.d j (P.d k (F a)) p) (fun b => P.d j (P.d l (G b)) p)
    fun b => P.d i (P.d l (G b)) p

theorem pairing_combination (k l i j : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 S) {v : Space → ℂ}
    (hv : Continuous v) (hs : HasCompactSupport v) :
    ∫ y, nullForm (fun m => P.d m (P.d k (combination A c F)))
        (fun m => P.d m (P.d l (combination B e G))) i j (t,y) * v y ∂P.μ t =
      ∑ x ∈ A ×ˢ B, (c x.1 t * e x.2 t) • ∫ y, nullForm (fun m => P.d m (P.d k (F x.1)))
        (fun m => P.d m (P.d l (G x.2))) i j (t,y) * v y ∂P.μ t := by
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) ((integral_finsetSum _ fun x _ =>
    (pairing_integrable (hF x.1) (hG x.2) k l i j ht hv hs).smul (c x.1 t * e x.2 t)).trans
      (Finset.sum_congr rfl fun x _ => integral_smul _ _))
  refine (congrArg (· * v y) (nullForm_combination hF hG k l i j (p := (t,y))
    ⟨ht,mem_univ y⟩)).trans ((Finset.sum_mul _ _ _).trans
      (Finset.sum_congr rfl fun x _ => smul_mul_assoc _ _ _))

/-- The majorants add up over all pairs, with the products of the bounds for the coefficients. -/
theorem NullBound.sum {z : β → ℝ} {k l : Fin 3} {C : α → β → ℝ≥0∞}
    (hc : ∀ a ∈ A, ∀ t, |c a t| ≤ w a)
    (he : ∀ b ∈ B, ∀ t, |e b t| ≤ z b) (h : ∀ a b, P.NullBound k l (F a) (G b) (C a b)) :
    P.NullBound k l (combination A c F) (combination B e G)
      (∑ x ∈ A ×ˢ B, ENNReal.ofReal (w x.1 * z x.2) * C x.1 x.2) := by
  choose H hm h₀ hn hb using h
  have hw {x : α × β} (hx : x ∈ A ×ˢ B) : 0 ≤ w x.1 * z x.2 :=
    mul_nonneg ((abs_nonneg _).trans (hc _ (Finset.mem_product.mp hx).1 0))
      ((abs_nonneg _).trans (he _ (Finset.mem_product.mp hx).2 0))
  refine ⟨∑ x ∈ A ×ˢ B, fun t => w x.1 * z x.2 * H x.1 x.2 t,?_,fun t => ?_,?_,?_⟩
  · rw [Finset.sum_fn]
    exact Finset.measurable_sum _ fun x _ => (hm _ _).const_mul _
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun x hx => mul_nonneg (hw hx) (h₀ _ _ t)
  · refine (eLpNorm_sum_le (fun x _ => ((hm _ _).const_mul _).aestronglyMeasurable)
      one_le_two).trans (Finset.sum_le_sum fun x hx => ?_)
    refine (eLpNorm_const_smul (w x.1 * z x.2) (H x.1 x.2) 2 _).trans_le ?_
    rw [Real.enorm_of_nonneg (hw hx)]
    exact mul_le_mul_right (hn _ _) _
  · have ha := (Filter.eventually_all_finset (A ×ˢ B)).mpr fun x _ => hb x.1 x.2
    filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t ha ht i j v hv hs
    rw [pairing_combination hF hG k l i j ht hv.continuous hs,Finset.sum_apply,
      ENNReal.ofReal_sum_of_nonneg fun x hx => mul_nonneg (hw hx) (h₀ _ _ t),Finset.sum_mul]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hx
    rw [enorm_smul,ENNReal.ofReal_mul (hw hx),mul_assoc,Real.enorm_eq_ofReal_abs,abs_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul (hc _ h₁ t) (he _ h₂ t) (abs_nonneg _)
      ((abs_nonneg _).trans (hc _ h₁ t)))) (ha x hx i j v hv hs)

end Pairs

end Product

end Curvature.ProductSlab.FixedPhase
