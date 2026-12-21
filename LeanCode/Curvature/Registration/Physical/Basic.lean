import Curvature.Geometry.NormalProduct
import Curvature.Geometry.Temporal.FullLevel
import Curvature.Geometry.MaximalSlab.Rescale

/-!
# Physical clock slabs and normal labels

`st:registration:slab`. The time parameter in the product and in the
Cauchy test is the actual physical time. The only required complete
metric is the independent metric on the connected label manifold.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)


/-- A physical slab. The ambient and label manifolds use their subspace
and Borel conventions. The time orientation determined by the clock
agrees with any given one for which the gradient is past directed. -/
structure Physical {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (F : ℝ × N → M) (a b : ℝ) (γ : BilinearField S N)
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] : Prop where
  interval : J.carrier = Icc a b
  space : Temporal.Space I g J t
  cauchy : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s
  param : Temporal.Parametrization I g J t F
  labelMetric : IsRiemannian S γ
  complete : labelMetric.LengthComplete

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


include h in
theorem lt : a < b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := J.proper
  rw [h.interval] at hx hy
  exact hx.1.trans_lt (hxy.trans_le hy.2)

def orientation : DivCurl.TimeOrientation I g := h.space.slab.orientation

def Smooth : Prop :=
  NormalLapse.Product (V := X) I g J t F ∧ Temporal.SmoothInverse I t h.param.label

def Vacuum : Prop := h.space.slab.metric.Vacuum

def slice (s : J) : N ≃ₘ^∞⟮S,S⟯ Leaf J t s := h.param.diffeo h.space s

theorem slice_apply (s : J) (z : N) : (h.slice s z).val = F (s,z) := rfl

def second (s : J) : BilinearField S (Leaf J t s) := (h.space.spacelike s).k

theorem second_pullback (s : J) :
    h.param.second h.space s = inducedField S S (h.slice s) (h.second s) :=
  h.param.second_pullback h.space s

theorem slice_metric (s : J) :
    h.param.metric s = inducedField S S (h.slice s) (inducedField S I (inclusion J t s) g) :=
  h.param.metric_pullback h.space s

include h in
theorem slice_riemannian (s : J) : IsRiemannian S (inducedField S I (inclusion J t s) g) :=
  (h.space.spacelike s).spatial

theorem orientation_eq (o : DivCurl.TimeOrientation I g)
    (ho : ∀ p, o.future p (-gradient I g t p)) : h.orientation = o := by
  have he : h.orientation.future = o.future := by
    funext p v
    obtain ⟨U,Y,_,hp,_,H⟩ := o.local_reference p
    obtain ⟨ht,hy⟩ := H p hp
    have hm := (h.space.slab.clock_cone_iff_dt_pos _).mp ((hy _).mp (ho p)).2
    exact propext ((h.space.slab.clock_cone_iff_reference ht hm v).trans (hy v).symm)
  have heq (r s : DivCurl.TimeOrientation I g) (hs : r.future = s.future) : r = s := by
    cases r
    cases s
    congr
  exact heq _ _ he

include h

theorem clock_normal (p : M) (v : TangentSpace I p) :
    mvfderiv I t p v = -g p (normal I g t p) v / lapse I g t p := by
  have hl := h.space.slab.lapse_pos p
  rw [normal,map_smul (g p),smul_apply,smul_eq_mul,h.space.slab.metric.gradient_pairing]
  field_simp

theorem future_iff (p : M) (v : TangentSpace I p) :
    h.orientation.future p v ↔ Timelike g v ∧ 0 < mvfderiv I t p v :=
  h.space.slab.future_iff_dt_pos p v

theorem causal_iff (p : M) (v : TangentSpace I p) :
    Causal.Future I g (normal I g t) p v ↔ v ≠ 0 ∧ g p v v ≤ 0 ∧ 0 < mvfderiv I t p v := by
  have he : 0 < mvfderiv I t p v ↔ g p (normal I g t p) v < 0 := by
    rw [h.clock_normal,div_pos_iff_of_pos_right (h.space.slab.lapse_pos p),neg_pos]
  rw [he]
  exact ⟨fun h => ⟨h.nonzero,h.causal,h.directed⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem boundary (p : M) : I.IsBoundaryPoint p ↔ t p = a ∨ t p = b := by
  rw [h.space.slab.boundary,h.interval,interior_Icc]
  have hv := h.space.slab.values p
  rw [h.interval] at hv
  simp only [Set.mem_sdiff,mem_Icc,mem_Ioo] at *
  grind

theorem boundary_eq : I.boundary M = t ⁻¹' {a} ∪ t ⁻¹' {b} := by
  ext p
  exact h.boundary p

end Physical
end Curvature.Registration
