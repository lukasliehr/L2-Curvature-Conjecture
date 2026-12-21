import Curvature.Registration.BoostImprovement.Estimates
import Curvature.Registration.BoostImprovement.Uniform

/-!
# Uniform improvement of a working branch

Lemma 32.27 (`st:fd034-2:boost-improvement`). The height, observer
tilt and normal speed refer to the original clock. The bounds for
the continuation theorem are given in the translated clock.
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

namespace TerminalSetting.Branch
attribute [local instance] Change.charts Change.manifold
open BoostImprovement
local notation "D" => 𝓘(ℝ,Model)
variable {d} {A : TerminalSetting d} {a : ℝ} (B : Branch A a)


theorem improve (hs : p.κ + p.η ≤ p.ε₀) {z : Model} (hz : z ∈ p.E a) :
    let ν := tilt I g t A.Y A.ref.G A.ref.ν (B.P z)
    1 ≤ ν ∧ ν ≤ 1 + p.L*(p.κ+p.η) ∧ 1+p.L*(p.κ+p.η) ≤ 9/8 ∧
      B.h z ∈ Icc (-(1/4)) 0 ∧
      ‖(mvfderiv I (spatial A.Y) (B.P z) (normalVelocity I g t (B.P z)) : X)‖ ≤ p.C₁ := by
  intro ν
  have hh := B.geometry hz
  have hl : 1 ≤ ν := hh.lower.trans_eq (B.boost_eq hz)
  have hu : ν ≤ 1 + p.L*(p.κ+p.η) := by
    have H := uniform B.start.1 B.uniqueDiff B.excess_smooth B.excess_zero B.slice_estimate hz
    rw [excess,B.boost_eq hz] at H
    exact (sub_le_iff_le_add'.mp H)
  have hv := hh.normal_speed
  rw [B.coordinate_speed hz,B.boost_eq hz] at hv
  refine ⟨hl,hu,by linarith [(p.small_bounds hs).1],⟨?_,(B.height z hz).2⟩,
    (p.improved_speed hs hl hu (d.lapse_le _) hv).2⟩
  exact height_bound B.start.1 hz.1 (B.local_graph.height_smooth.of_le (by simp))
    B.height_zero (fun _ hw => (B.geometry hw).vertical_bounds)
    (mem_ball_zero_iff.mpr hz.2)

private theorem projected_speed {z : Model} (hz : z ∈ p.E a)
    (v : TangentSpace I (B.P z)) (hv : Causal.Future I g (normal I g t) (B.P z) v) :
    ‖mvfderiv I (spatial A.Y) (B.P z) v‖ ≤ 5*p.C₀ * mvfderiv I t (B.P z) v := by
  have H := (B.geometry hz).speed v (Or.inr hv)
  rw [B.coordinate_speed hz] at H
  exact H.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) p.speed_pos.le) (d.lapse_le _))
    ((d.physical.causal_iff _ _).mp hv).2.2.le)

theorem improved_bounds (hs : p.κ + p.η ≤ p.ε₀) :
    Bounds I g (d.physical.shift.clock t) A.Y A.ref.G A.ref.ν p.Q₁ (9/8) (5*p.C₀)
      (shift p B.P) (graphDomain (a-p.lower) (p.upper-p.lower)
        (radius p.R p.Cb (p.upper-p.lower))) := by
  let D₀ := graphDomain (a-p.lower) (p.upper-p.lower) (radius p.R p.Cb (p.upper-p.lower))
  have hm (z : Model) (hz : z ∈ D₀) : (z.1+p.lower,z.2) ∈ p.E a := by
    apply (domain_iff (A := A) _).mp
    simpa only [add_sub_cancel_right,Prod.mk.eta] using hz
  have ht := d.physical.space.slab.clock
  have he : normal I g (d.physical.shift.clock t) = normal I g t :=
    funext fun _ => (d.physical.translate_clock _).2.2.2
  refine ⟨by norm_num,mul_pos (by norm_num) p.speed_pos,?_,?_,?_,?_⟩
  · intro z hz
    rw [d.physical.shift.lapse_eq ht]
    exact d.lapse_le _
  · intro z hz
    obtain ⟨_,h₁,h₂,_⟩ := B.improve hs (hm z hz)
    unfold tilt pushedNormal
    rw [he]
    exact h₁.trans h₂
  · intro z hz v hv
    rw [he] at hv
    rw [d.physical.shift.d_clock ht,show d.physical.shift.slope = 1 from rfl,one_smul]
    exact B.projected_speed (hm z hz) v hv
  · intro z hz
    exact B.in_box (hm z hz)

end TerminalSetting.Branch
end Curvature.Registration
