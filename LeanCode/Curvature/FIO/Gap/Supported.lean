import Curvature.FIO.Gap.Second

/-!
# Multiplication on spectral subspaces

On a measurable band the multiplier can be arbitrary outside its
specified interval set. Extend it by the positive lower endpoint
and restrict the resulting map to the closed subspace. This realizes
the two uses of `fio:gap` without any support assumption on the
operator whose output is being tested.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section

namespace Curvature.FIO.Gap
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Set α} {a A R : ℝ}

def supported (μ : Measure α) (E : Set α) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | ∀ᵐ x ∂μ, x ∉ E → f x = 0}
  zero_mem' := (Lp.coeFn_zero ℂ 2 μ).mono fun _ he _ => he
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg,Lp.coeFn_add f g] with x h₁ h₂ he hx
    rw [he,Pi.add_apply,h₁ hx,h₂ hx,add_zero]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf,Lp.coeFn_smul c f] with x h he hx
    rw [he,Pi.smul_apply,h hx,smul_zero]

theorem supported_closed (μ : Measure α) (hE : MeasurableSet E) :
    IsClosed (supported μ E : Set (Lp ℂ 2 μ)) := by
  let m := E.indicator (fun _ => (1:ℂ))
  have hm : MemLp m ⊤ μ :=
    ((memLp_top_of_bound aestronglyMeasurable_const 1
      (.of_forall fun _ => norm_one.le)) : MemLp (fun _ : α => (1:ℂ)) ⊤ μ).indicator hE
  let P := (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (hm.toLp _)
  have he (f : Lp ℂ 2 μ) : ⇑(P f) =ᵐ[μ] fun x => m x * f x := by
    have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp _) f
    filter_upwards [hh,hm.coeFn_toLp] with x hx h'
    exact hx.trans (by rw [h']; rfl)
  have hset : (supported μ E : Set (Lp ℂ 2 μ)) = {f | P f = f} := by
    ext f
    change (∀ᵐ x ∂μ, x ∉ E → f x = 0) ↔ P f = f
    constructor
    · intro hf
      apply Lp.ext
      filter_upwards [hf,he f] with x hx hy
      by_cases h : x ∈ E
      · rw [hy,show m x = 1 from indicator_of_mem h _,one_mul]
      rw [hy,hx h,mul_zero]
    · intro hf
      have hh := he f
      rw [hf] at hh
      filter_upwards [hh] with x hx h
      exact hx.trans (by rw [show m x = 0 from indicator_of_notMem h _,zero_mul])
  rw [hset]
  exact isClosed_eq P.continuous continuous_id

namespace Multiplier
variable (r : Multiplier μ a A)

def localize {m : α → ℝ} (ha : 0 < a) (haA : a ≤ A) (hE : MeasurableSet E)
    (hm : Measurable m) (hr : ∀ᵐ x ∂μ, x ∈ E → m x ∈ Icc a A) :
    Multiplier μ a A := by
  classical
  refine ⟨E.piecewise m (fun _ => a),hm.piecewise hE measurable_const,?_,ha,haA⟩
  filter_upwards [hr] with x hx
  by_cases h : x ∈ E
  · rw [piecewise_eq_of_mem _ _ _ h]
    exact hx h
  rw [piecewise_eq_of_notMem _ _ _ h]
  exact left_mem_Icc.mpr haA

theorem preserves (E : Set α) (f : Lp ℂ 2 μ) (hf : f ∈ supported μ E) :
    r.op f ∈ supported μ E := by
  filter_upwards [hf,r.op_ae f] with x hx he h
  rw [he,hx h,mul_zero]

def compress (E : Set α) : supported μ E →L[ℂ] supported μ E :=
  r.op.restrict (r.preserves E)

theorem compress_ae (f : supported μ E) :
    ⇑(r.compress E f).val =ᵐ[μ] fun x => (r.val x : ℂ) * f.val x :=
  r.op_ae f.val

theorem localize_ae {m : α → ℝ} (ha : 0 < a) (haA : a ≤ A) (hE : MeasurableSet E)
    (hm : Measurable m) (hr : ∀ᵐ x ∂μ, x ∈ E → m x ∈ Icc a A) (f : supported μ E) :
    ⇑((localize ha haA hE hm hr).compress E f).val =ᵐ[μ] fun x => (m x : ℂ) * f.val x := by
  classical
  filter_upwards [(localize ha haA hE hm hr).compress_ae f,f.property] with x he hf
  by_cases hx : x ∈ E
  · rw [he,show (localize ha haA hE hm hr).val x = m x from piecewise_eq_of_mem E m (fun _ => a) hx]
  rw [he,hf hx,mul_zero,mul_zero]

theorem compress_norm (E : Set α) : ‖r.compress E‖ ≤ A :=
  ContinuousLinearMap.opNorm_le_bound _ r.upper_pos.le fun f =>
    r.op.le_of_opNorm_le r.op_norm f.val

theorem compress_gap (E : Set α) :
    ‖(A:ℂ) • ContinuousLinearMap.id ℂ (supported μ E) - r.compress E‖ ≤ A-a :=
  ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr r.ordered) fun f =>
    ((A:ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) - r.op).le_of_opNorm_le r.gap_norm f.val

theorem compress_cayley (E : Set α) (hR : A ≤ R) :
    Cayley (r.compress E) (r.sqrt.compress E) R := by
  refine ⟨_,r.ratio hR,fun f => ?_⟩
  let u := (r.shift R (r.upper_pos.trans_le hR)).inv.compress E f
  obtain ⟨he,hc,hn⟩ := r.resolve_spec hR f.val
  exact ⟨u,Subtype.ext he,hc,hn⟩

end Multiplier
end Curvature.FIO.Gap
