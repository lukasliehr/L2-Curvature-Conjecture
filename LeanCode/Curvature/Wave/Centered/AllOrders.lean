import Curvature.Wave.Centered.AllOrders.Forcing

/-!
# Smooth inhomogeneous evolution on both sides of zero

For `st:fd029-3:linear-step`, first solve the backward problem to
produce the data at −T, then solve the translated problem on [0,2T].
This gives a single smooth curve through the central time. The forcing,
initial value, and equation agree at every Sobolev order, including at
the two closed endpoints.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Centered

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ} {u₀ : Data d q} {f : Tower d q}

/-- A single solution of the centered equation. In the Sobolev identity
the coefficient fields are evaluated at translated time `t+T`. -/
structure AllOrders (hfor : (S.shift T).Bounded (2*T) lam Λ)
    (u₀ : Data d q) (f : Tower d q) where
  u : Tower d q
  v : Tower d q
  solution : Point d → Eucl q
  force : Point d → Eucl q
  initial : ∀ m, u m 0 = u₀ m
  smooth : ∀ m, ContDiffOn ℝ ∞ (u m) (Icc (-T) T)
  smooth_derivative : ∀ m, ContDiffOn ℝ ∞ (v m) (Icc (-T) T)
  compatible : ∀ t ∈ Icc (-T) T, Compatible (fun m => u m t)
  compatible_derivative : ∀ t ∈ Icc (-T) T, Compatible (fun m => v m t)
  derivative : ∀ m t, t ∈ Icc (-T) T → HasDerivWithinAt (u m) (v m t) (Icc (-T) T) t
  equation : ∀ m t, t ∈ Icc (-T) T →
    hfor.solves none m (t+T) (u (m+1) t) (v m t) (f m t)
  joint : ContDiffOn ℝ ∞ solution (centeredSlab T)
  source_smooth : ContDiffOn ℝ ∞ force (centeredSlab T)
  represents : ∀ t ∈ Icc (-T) T, (fun x => solution (t,x)) =ᵐ[volume] physical 0 (u 0 t)
  source : ∀ t ∈ Icc (-T) T, (fun x => force (t,x)) =ᵐ[volume] physical 0 (f 0 t)
  pointwise : ∀ t ∈ Icc (-T) T, ∀ x, S.A₀ (t,x) (dtCentered T solution (t,x)) +
    (∑ j, S.A j (t,x) (dx solution j (t,x))) + S.B (t,x) (solution (t,x)) = force (t,x)
  initial_value : ∀ a : Eucl d → Eucl q, Continuous a → a =ᵐ[volume] physical 0 (u₀ 0) →
    (fun x => solution (0,x)) = a

private theorem translate_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} {t : ℝ} {v : E} (h : HasDerivWithinAt w v (Icc 0 (2*T)) (t+T)) :
    HasDerivWithinAt (fun r => w (r+T)) v (Icc (-T) T) t := by
  have he : HasDerivWithinAt (fun r => r+T) 1 (Icc (-T) T) t :=
    ((hasDerivAt_id' t).add_const T).hasDerivWithinAt
  have hd := h.scomp_of_eq t he (fun _ => translate_time) rfl
  rw [one_smul] at hd
  exact hd

theorem solve_all [NeZero d] (hfor : (S.shift T).Bounded (2*T) lam Λ)
    (hshort : (S.shift T).Bounded T lam Λ) (hback : S.backward.Bounded T lam Λ)
    (h₀ : Compatible u₀) (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc (-T) T))
    (hfc : ∀ t ∈ Icc (-T) T, Compatible (fun m => f m t)) :
    Nonempty (AllOrders hfor u₀ f) := by
  obtain ⟨b⟩ := hback.euclidean h₀ (backwardForce_smooth hf)
    (fun _ ht => backwardForce_compatible hfc ht)
  obtain ⟨e⟩ := hfor.euclidean (b.compatible T (right_mem_Icc.mpr hshort.time.le))
    (shiftForce_smooth hf) (fun _ ht => shiftForce_compatible hfc ht)
  have he : MapsTo (fun r => r+T) (Icc (-T) T) (Icc 0 (2*T)) := fun _ h => translate_time h
  have hd : ContDiffOn ℝ ∞ (fun r => r+T) (Icc (-T) T) := contDiffOn_id.add contDiffOn_const
  refine ⟨⟨fun m t => e.u m (t+T),fun m t => e.v m (t+T),e.solution ∘ translate T,
    e.force ∘ translate T,?_,fun m => (e.smooth m).comp hd he,
    fun m => (e.smooth_derivative m).comp hd he,fun _ ht => e.compatible _ (he ht),
    fun _ ht => e.compatible_derivative _ (he ht),fun m t ht => translate_curve (e.derivative m _ (he ht)),
    ?_,translate_joint e.joint,translate_joint e.source_smooth,
    fun _ ht => e.represents _ (he ht),?_,fun _ ht =>
      translate_solves_force hshort.time e.joint e.pointwise ht,?_⟩⟩
  · intro m
    rw [zero_add]
    exact middle_all b e hshort h₀ m
  · intro m t ht
    simpa only [shiftForce,add_sub_cancel_right] using e.equation m (t+T) (he ht)
  · intro t ht
    simpa only [shiftForce,add_sub_cancel_right,translate,Function.comp_apply] using
      e.source (t+T) (he ht)
  · intro a ha hr
    funext x
    rw [Function.comp_apply,translate,zero_add,middle_pair b e hshort]
    exact congrFun (b.initial_value a ha hr) x

end Curvature.Wave.Centered
