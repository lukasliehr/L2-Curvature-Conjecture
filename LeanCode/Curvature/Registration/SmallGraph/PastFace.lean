import Curvature.Registration.SmallGraph.PastLabels

/-!
# The reflected reference face

For `st:fe001-1:graphs` equip the one-sided model with the pulled-back
metric and normal. The normal points outward since its original
time component is strictly positive.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Scalar (Target)
open Sobolev (axis)
open Einstein.Cap (Half Face)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)

namespace Past

variable {V : Opens Target} {R : Reference V}

open Metric
open Temporal (Leaf)
open Einstein (point spacePart)

variable {M : Type*} [TopologicalSpace M] {t : M → ℝ} {J : Time.Domain} {c : J}
    {e : OpenPartialHomeomorph (Leaf J t c) X} {a : ℝ}
    (ha : 0 < a) (hv : R.V = cylinder a 6) (he : e.target = ball 0 5)
    (hy : ⇑R.y = Subtype.val) (hu : R.y.source = univ)

variable [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (hc : e ∈ maximalAtlas S ∞ (Leaf J t c))
    (ht : ∀ q, R.o.future q (axis 0)) (hz : R.metric.toSmoothMetric.Vacuum)
    (hp : ∀ q ∈ e.source, ∀ v, v ≠ 0 →
      0 < inducedField S D₄ (R.zeroLevel ∘ e) R.g q v v)

include ha hv he hy hc

theorem label_metric (q : patch e) :
    inducedField S I (label ha hv he hy) (pull R.g) q =
      inducedField S D₄ (R.zeroLevel ∘ e) R.g q.val := by
  rw [← induced_label ha hv he hy hc]
  ext u v
  have hd := (label_smooth ha hv he hy hc).mdifferentiable (by simp) q
  rw [inducedField_apply,inducedField_apply,mfderiv_comp _ (into_smooth.mdifferentiable (by simp) _) hd]
  rfl

include hu

theorem label_orthogonal (q : patch e) (v : TangentSpace S q) :
    let j := label ha hv he hy
    pull R.g (j q) (field R (j q)) (mfderiv S I j q v) = 0 := by
  intro j
  have hm : into (j q) ∈ R.y.source := by rw [hu]; exact mem_univ _
  have hd : MDifferentiableAt S I j q :=
    (label_smooth ha hv he hy hc).mdifferentiable (by simp) q
  have hi := (into_smooth (V := V)).mdifferentiable (by simp)
  have heq : R.τ ∘ into ∘ j = fun _ => (0:ℝ) := by
    funext p
    rw [Function.comp_apply,Function.comp_apply,show into (j p) = _ from into_label ha hv he hy p]
    exact R.zeroLevel_time (maps_zero ha hv he p.property)
  have hτ := (R.τ_smooth.contMDiffAt (R.y.open_source.mem_nhds hm)).mdifferentiableAt (by simp)
  have hh := mfderiv_comp q hτ ((hi _).comp q hd)
  rw [heq,mfderiv_const,mfderiv_comp q (hi _) hd] at hh
  rw [pull,inducedField_apply,field_push]
  exact R.T_orthogonal hm (DFunLike.congr_fun hh.symm v)

omit ha hv he hc in
theorem field_inward (q p : region V) : 0 < (-1:ℝ) * chartD I p q (field R q) 0 := by
  have hm : into q ∈ R.y.source := by rw [hu]; exact mem_univ _
  have hh := R.ν_time (R.y.map_source hm)
  rw [hy] at hh
  rw [chartD_apply,field,T_eq hy hu]
  change 0 < (-1:ℝ) * -R.ν (into q).val 0
  simpa using hh

include ht hz hp

def face : Face (patch e) (region V) (-1) where
  g := pull R.g
  j := label ha hv he hy
  T q := field R (label ha hv he hy q)
  o := orientation ht
  sign := Or.inl rfl
  atlas := atlas V
  metric := lorentzian R.metric
  vacuum := vacuum R.metric hz
  embedding := label_embedding ha hv he hy hc
  smooth := label_smooth ha hv he hy hc
  positive q v h := by
    rw [label_metric ha hv he hy hc]
    exact hp q.val q.property v h
  boundary := label_boundary ha hv he hy
  relative := label_relative ha hv he hy
  unit q := by
    rw [pull,inducedField_apply,field_push]
    exact R.T_unit (by rw [hu]; exact mem_univ _)
  normal := label_orthogonal ha hv he hy hu hc
  future q := by
    change R.o.future _ (mfderiv I D₄ into _ (field R _))
    rw [field_push]
    exact R.T_future (by rw [hu]; exact mem_univ _)
  inward q p _ := field_inward hy hu _ p

theorem face_metric (q : patch e) :
    (face ha hv he hy hu hc ht hz hp).h q =
      inducedField S D₄ (R.zeroLevel ∘ e) R.g q.val :=
  label_metric ha hv he hy hc q

theorem face_second (q : patch e) :
    (face ha hv he hy hu hc ht hz hp).k q =
      inducedField S D₄ (R.zeroLevel ∘ e) R.k q.val := by
  rw [← induced_label ha hv he hy hc]
  ext u v
  exact second_pullback hy hu ((label_smooth ha hv he hy hc).mdifferentiable (by simp) q) u v

end Past
end Curvature.Registration.SmallGraph
