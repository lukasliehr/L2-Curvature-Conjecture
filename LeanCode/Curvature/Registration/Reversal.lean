import Curvature.Registration.Reversal.Second

/-!
# Time reversal of a physical slab

`st:registration:reversal`. The manifold, metric, boundary and label
metric are fixed. The real time coordinate is reflected about the
midpoint of the interval. Use the same spatial charts on the full
leaves and the opposite cone on all nonzero causal vectors.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)

namespace Physical

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ)


def reflection : Change J J where
  e :=
    { toFun := fun s => a+b-s
      invFun := fun s => a+b-s
      left_inv := fun _ => sub_sub_cancel _ _
      right_inv := fun _ => sub_sub_cancel _ _
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  slope := -1
  sign := Or.inr rfl
  mem s := by
    rw [h.interval]
    change s ∈ Icc a b ↔ a+b-s ∈ Icc a b
    rw [mem_Icc,mem_Icc]
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  smooth := contDiff_const.sub contDiff_id
  derivative s := (hasDerivAt_id' s).const_sub _
  inverse s := (hasDerivAt_id' s).const_sub _

theorem reflection_index (s : J) : (h.reflection.index.symm s).val = a+b-s.val := rfl

theorem reverse_clock (p : M) : h.reflection.clock t p = a+b-t p := rfl

theorem reverse_labels (s : ℝ) (z : N) : h.reflection.labels F (s,z) = F (a+b-s,z) := rfl

theorem reverse :
    letI := h.reflection.charts (t := t)
    letI := h.reflection.manifold (t := t)
    Physical I g J (h.reflection.clock t) (h.reflection.labels F) a b γ :=
  Change.physical h h.reflection h.interval

theorem reverse_leaf (s : J) :
    (fun p => h.reflection.clock t p = s.val) = (fun p => t p = a+b-s.val) :=
  h.reflection.predicate t s

theorem reverse_inclusion (s : J) :
    letI := h.reflection.charts (t := t)
    inclusion J t (h.reflection.index.symm s) ∘ h.reflection.relabel (t := t) s =
      inclusion J (h.reflection.clock t) s :=
  funext (h.reflection.relabel_apply s)

theorem reverse_endpoints : h.reflection.e a = b ∧ h.reflection.e b = a := by
  change a+b-a = b ∧ a+b-b = a
  constructor <;> ring

theorem reverse_differential (p : M) :
    mvfderiv I (h.reflection.clock t) p = -mvfderiv I t p :=
  (h.reflection.d_clock h.space.slab.clock p).trans (neg_one_smul ℝ _)

theorem reverse_gradient (p : M) :
    gradient I g (h.reflection.clock t) p = -gradient I g t p :=
  (h.reflection.gradient_eq h.space.slab.clock p).trans (neg_one_smul ℝ _)

theorem reverse_lapse (p : M) :
    lapse I g (h.reflection.clock t) p = lapse I g t p :=
  h.reflection.lapse_eq h.space.slab.clock p

theorem reverse_normal (p : M) :
    normal I g (h.reflection.clock t) p = -normal I g t p :=
  (h.reflection.normal_eq h.space.slab.clock p).trans (neg_one_smul ℝ _)

theorem reverse_velocity (p : M) :
    normalVelocity I g (h.reflection.clock t) p = -normalVelocity I g t p :=
  (h.reflection.velocity_eq h.space.slab.clock p).trans (neg_one_smul ℝ _)

theorem reverse_orientation (p : M) (v : TangentSpace I p) :
    letI := h.reflection.charts (t := t)
    letI := h.reflection.manifold (t := t)
    h.reverse.orientation.future p v ↔ h.orientation.future p (-v) := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  rw [h.reverse.future_iff,h.future_iff,h.reverse_differential,neg_apply,map_neg,
    Timelike,Timelike,map_neg (g p),neg_apply,map_neg,neg_neg]

theorem reverse_causal (D : Time.Domain) (c : ℝ → M) :
    Causal.Curve I g (-(normal I g (h.reflection.clock t))) D c ↔
      Causal.Curve I g (normal I g t) D c := by
  have hn : normal I g (h.reflection.clock t) = -normal I g t := funext h.reverse_normal
  rw [hn,neg_neg]

theorem reverse_future (D : Time.Domain) (c : ℝ → M) :
    Causal.Curve I g (normal I g (h.reflection.clock t)) D c ↔
      Causal.Curve I g (-normal I g t) D c := by
  rw [show normal I g (h.reflection.clock t) = -normal I g t from funext h.reverse_normal]

/-- Pull back the original second form by the identity of corresponding
full leaves. No derivative normal to the leaf enters this operation. -/
theorem reverse_second (s : J) :
    letI := h.reflection.charts (t := t)
    letI := h.reflection.manifold (t := t)
    h.reverse.second s = -inducedField S S (h.reflection.relabel (t := t) s)
      (h.second (h.reflection.index.symm s)) := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  change Hypersurface.secondForm S I h.space.slab.metric.toSmoothMetric
    (inclusion J (h.reflection.clock t) s)
    (fun p => normal I g (h.reflection.clock t) p.val) = _
  simp only [h.reverse_normal]
  exact Reversal.transfer_second h.space.slab.metric.toSmoothMetric
    (h.reflection.predicate t s) (normal I g t)

theorem reverse_smooth (hs : h.Smooth) :
    letI := h.reflection.charts (t := t)
    letI := h.reflection.manifold (t := t)
    h.reverse.Smooth := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  exact h.reverse.smooth_of_clock (h.reflection.smooth_clock hs.1.clock)

theorem reverse_vacuum (hv : h.Vacuum) :
    letI := h.reflection.charts (t := t)
    letI := h.reflection.manifold (t := t)
    h.reverse.Vacuum := hv

end Physical
end Curvature.Registration
