import Curvature.Registration.GraphMetric.Parameters

/-!
# Clocks, metric and speeds in the normal reference chart

Lemma 32.20 (st:fd034-2:graph-metric). The estimates use the derivative
within the physical parameter domain. At either face this computes the
full differential of each smooth germ. The spatial block on the left
is the actual induced physical metric evaluated on horizontal inputs.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A" => 𝓘(ℝ,Model)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace GraphMetric

/-- All estimates refer to the same point, phase height and comparison
map. The speed estimate also includes the zero vector. -/
structure Estimates (d : MatchedData p I g J t F γ I' g' J' τ)
    (P : Model → M) (η : Model → ℝ) (Φ : M → M') (D : Set Model) (z : Model) : Prop where
  lower : 1 ≤ Boost.value I I' g g' t τ Φ (P z)
  future : d.physical.orientation.future (P z) (mfderivWithin A I P D z (1,0))
  vertical : fderivWithin ℝ η D z (1,0) =
    lapse I g t (P z) / (Boost.value I I' g g' t τ Φ (P z) * lapse I' g' τ (Φ (P z)))
  vertical_bounds : fderivWithin ℝ η D z (1,0) ∈ Ioc 0 3
  slope : ∀ v : X, |fderivWithin ℝ η D z (0,v)| ≤
    5 * Real.sqrt p.M * Real.sqrt (Boost.value I I' g g' t τ Φ (P z)-1) * ‖v‖
  metric : ∀ v : X, let w := mfderivWithin A I P D z (0,v)
    p.G⁻¹ * ‖v‖^2 ≤ g (P z) w w ∧ g (P z) w w ≤ p.M * ‖v‖^2
  speed : ∀ v : TangentSpace I (P z), v = 0 ∨ Causal.Future I g (normal I g t) (P z) v →
    ‖mvfderiv I (Einstein.spacePart ∘ d.reference.y.toFun ∘ Φ) (P z) v‖ ≤
      5 * p.C₀ * lapse I g t (P z) * mvfderiv I t (P z) v
  normal_speed : ‖mvfderiv I (Einstein.spacePart ∘ d.reference.y.toFun ∘ Φ) (P z)
      (normalVelocity I g t (P z))‖ ≤
    lapse I g t (P z) * Real.sqrt p.M * Real.sqrt (Boost.value I I' g g' t τ Φ (P z)^2 - 1)

end GraphMetric

namespace MatchedData

variable {P : Model → M} {Φ : M → M'} {D : Set Model} {η : Model → ℝ}
    {z : Model} {W : Set M}

theorem graph_metric (hz : z ∈ D) (hD : UniqueDiffWithinAt ℝ D z)
    (hP : MDifferentiableWithinAt A I P D z) (hη : DifferentiableWithinAt ℝ η D z)
    (ht : EqOn (t ∘ P) Prod.fst D)
    (hy : EqOn (d.reference.y.toFun ∘ Φ ∘ P) (fun w => Einstein.point (η w) w.2) D)
    (hΦ : IsometryOn I I' g g' W Φ) (hq : P z ∈ W)
    (hl : Φ (P z) ∈ d.reference.y.source) (hi : Einstein.point (η z) z.2 ∈ p.Q)
    (hf : ∀ v, d.physical.orientation.future (P z) v →
      d.reference.orientation.future (Φ (P z)) (mfderiv I I' Φ (P z) v))
    (hν : Boost.value I I' g g' t τ Φ (P z) ≤ 5/4) :
    GraphMetric.Estimates d P η Φ D z := by
  let L := mfderiv I I' Φ (P z)
  let Z := mfderivWithin A I P D z
  let T := normal I g t (P z)
  have he : d.reference.y.toFun (Φ (P z)) = Einstein.point (η z) z.2 := hy hz
  have B := d.reference_boost hΦ hq hl (he.symm ▸ hi) hf hν
  have ht' := GraphMetric.clock_deriv hD hP
    (d.physical.space.slab.clock.mdifferentiable one_ne_zero (P z)) ht hz
  have hd := (d.reference.smooth.contMDiffAt
    (d.reference.source_open.mem_nhds hl)).mdifferentiableAt (by simp)
  have hy' := GraphMetric.vector_deriv hD hP hη (hΦ.differentiable hq) hd hy hz
  have hn := d.physical.space.slab.lapse_pos (P z)
  have hL (v : TangentSpace I (P z)) :
      g' (Φ (P z)) (L T) (L v) = -lapse I g t (P z) * mvfderiv I t (P z) v := by
    rw [← show g (P z) T v = _ from hΦ.metric _ hq T v]
    unfold T
    rw [normal,map_smul (g _),smul_apply,smul_eq_mul,
      d.physical.space.slab.metric.gradient_pairing]
  have hv := B.vertical (L (Z (1,0))) (d := fderivWithin ℝ η D z (1,0)) hn (d.lapse_le _)
    ((hL _).trans (by rw [show mvfderiv I t (P z) (Z (1,0)) = 1 from ht' _, mul_one]))
    ((hy' _).trans (by rw [← Einstein.spacetime_time, ← map_smul]; simp [Einstein.point,Prod.smul_mk]))
  have H (v : X) := B.spatial (L (Z (0,v))) (x := v) (d := fderivWithin ℝ η D z (0,v))
    ((hL _).trans (by rw [show mvfderiv I t (P z) (Z (0,v)) = 0 from ht' _, mul_zero]))
    (hy' _)
  have hx (v : TangentSpace I (P z)) :
      mvfderiv I (Einstein.spacePart ∘ d.reference.y.toFun ∘ Φ) (P z) v =
        mvfderiv I' (Einstein.spacePart ∘ d.reference.y.toFun) (Φ (P z)) (L v) :=
    mfderiv_comp_apply _ (spaceProjection.differentiableAt.mdifferentiableAt.comp _ hd)
      (hΦ.differentiable hq) v
  refine ⟨B.lower,?_,hv.1,hv.2.1,fun v => (H v).1,?_,?_,?_⟩
  · apply (d.physical.future_iff _ _).mpr
    refine ⟨?_,(ht' _).symm ▸ (by norm_num : (0:ℝ) < 1)⟩
    rw [Timelike, hΦ.metric _ hq]
    exact hv.2.2
  · intro v
    dsimp only
    rw [hΦ.metric _ hq]
    exact (H v).2
  · intro v h
    rcases h with rfl|h
    · simp
    rw [hx]
    have h₁ : g' (Φ (P z)) (L v) (L v) ≤ 0 :=
      (hΦ.metric _ hq _ _).symm.trans_le h.causal
    have h₂ : g' (Φ (P z)) (L T) (L v) < 0 :=
      (hΦ.metric _ hq _ _).symm.trans_lt h.directed
    exact (B.causal _ h₁ h₂).trans_eq (by rw [hL,neg_mul,neg_neg,mul_assoc (5*p.C₀)])
  · rw [hx,normalVelocity,map_smul]
    exact B.velocity hn

end MatchedData
end Curvature.Registration
