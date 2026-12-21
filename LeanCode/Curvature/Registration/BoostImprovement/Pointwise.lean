import Curvature.Registration.BoostImprovement.Directional
import Curvature.Registration.GraphMetric

/-!
# Pulling the derivative of the boost to the graph coordinates

The within derivative computes the two directions of the parametrization
also on the top face, for `st:fd034-2:boost-improvement`.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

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

open scoped Real
local notation "D" => 𝓘(ℝ,Model)

namespace MatchedData

variable {W : Set M} {Φ : M → M'} {s : J}
    {P : Model → M} {η : Model → ℝ} {a : ℝ} {z : Model}

theorem pointwise_boost (hz : z ∈ p.E a) (hD : UniqueDiffWithinAt ℝ (p.E a) z)
    (hP : MDifferentiableWithinAt D I P (p.E a) z) (ht : EqOn (t ∘ P) Prod.fst (p.E a))
    (hΦ : IsometryOn I I' g g' W Φ) (hp : P z ∈ W) (hy : t (P z) = s.val)
    (hν : Boost.value I I' g g' t τ Φ (P z) ≤ 5/4)
    (hm : GraphMetric.Estimates d P η Φ (p.E a) z) :
    let u : Model → ℝ := fun w => Boost.value I I' g g' t τ Φ (P w) - 1
    let C := 2 * (p.κ + p.M*p.η + d.sliceK s ⟨P z,hy⟩ + d.reference.q (Φ (P z)))
    |fderivWithin ℝ u (p.E a) z (1,0)| ≤ 2 * C ∧
      ∀ v : X, |fderivWithin ℝ u (p.E a) z (0,v)| ≤ √p.G * C * ‖v‖ := by
  intro u C
  let Z := mfderivWithin D I P (p.E a) z
  let ν := Boost.value I I' g g' t τ Φ
  let α := mvfderiv I ν (P z)
  let T := normal I g t (P z)
  let n := lapse I g t (P z)
  have he (v : Model) : fderivWithin ℝ u (p.E a) z v = α (Z v) := by
    have H := mfderiv_comp_mfderivWithin z
      ((d.regular_boost hΦ hp).mdifferentiableAt (by simp)) hP hD.uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at H
    change fderivWithin ℝ (fun w => (ν ∘ P) w - 1) (p.E a) z v = _
    rw [fderivWithin_sub_const]
    exact DFunLike.congr_fun H v
  have hw (v : Model) : g (P z) (Z v) T = -(n * v.1) :=
    (d.clock_pairing (Z v)).trans (by
      rw [GraphMetric.clock_deriv hD hP
        (d.physical.space.slab.clock.mdifferentiable one_ne_zero (P z)) ht hz])
  obtain ⟨b,hb,hb'⟩ := d.boost_frame hΦ (s := s) ⟨P z,hy⟩ hp
    ⟨zero_le_one.trans hm.lower,hν⟩
  have hn : n ∈ Ioc 0 1 := ⟨d.physical.space.slab.lapse_pos _,d.lapse_le _⟩
  constructor
  · rw [he]
    have htime : g (P z) (Z (1,0)) (Z (1,0)) < 0 := ((d.physical.future_iff _ _).mp hm.future).1
    exact b.vertical (w := Z (1,0)) htime.le hn
      ((hw (1,0)).trans (by simp)) hb hb'
  · intro v
    rw [he,mul_right_comm]
    have hG : p.M ≤ p.G := by unfold CapParameters.G; linarith [p.one_le]
    have h := (hm.metric v).2.trans (mul_le_mul_of_nonneg_right hG (sq_nonneg _))
    exact b.horizontal (w := Z (0,v)) (by positivity : 0 ≤ √p.G * ‖v‖)
      ((hw (0,v)).trans (by simp)) (by rw [mul_pow,Real.sq_sqrt p.G_pos.le]; exact h) hb'

end MatchedData
end Curvature.Registration
