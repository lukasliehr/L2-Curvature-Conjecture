import Curvature.Registration.TerminalInfimum.Glue
import Curvature.Registration.Threshold

/-!
# Strict bounds at the entire lower rim

In `st:fd034-2:terminal-infimum`, the boost is defined and continuous
wherever the registration lies in the extension chart. The velocity
uses the original physical clock, unchanged by translation.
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

namespace TerminalSetting

attribute [local instance] Change.charts Change.manifold

variable {d} {A : TerminalSetting d} {a b : ℝ} {z : Model}

namespace Infimum

def speed (A : TerminalSetting d) (q : M) :=
  ‖(mvfderiv I (spatial A.Y) q (normalVelocity I g t q) : X)‖

def boost (A : TerminalSetting d) := tilt I g t A.Y A.ref.G A.ref.ν

def margin (A : TerminalSetting d) (q : M) : Prop :=
  boost A q ∈ Icc 1 (1+p.L*(p.κ+p.η)) ∧ 1+p.L*(p.κ+p.η) ≤ 9/8 ∧
  A.Y q 0 ∈ Icc (-(1/4)) 0 ∧ speed A q ≤ p.C₁

def strict (A : TerminalSetting d) : Set M :=
  ((A.Y ⁻¹' A.ref.V) ∩ (boost A) ⁻¹' Iio (5/4)) ∩
    {q | A.Y q 0 ∈ Ioo (-(1/2)) 0}

theorem continuous_speed (A : TerminalSetting d) : Continuous (speed A) := by
  apply (Crossing.normal_speed_continuous d.physical.translate A.registered.solution.smooth).congr
  intro q
  rw [d.physical.shift.velocity_eq d.physical.space.slab.clock,
    show d.physical.shift.slope = 1 from rfl,one_smul]
  rfl

theorem continuous_boost (A : TerminalSetting d) :
    ContinuousOn (boost A) (A.Y ⁻¹' A.ref.V) := by
  have hc := A.registered.solution.smooth.continuous.continuousOn (s := A.Y ⁻¹' A.ref.V)
  have he : MapsTo A.Y (A.Y ⁻¹' A.ref.V) A.ref.V := fun _ h => h
  exact (((A.ref.G_smooth.continuousOn.comp hc he).clm_apply
    (d.physical.pushedNormal_continuous A.registered.solution.smooth).continuousOn).clm_apply
      (A.ref.ν_smooth.continuousOn.comp hc he)).neg

theorem strict_open (A : TerminalSetting d) : IsOpen (strict A) := by
  have hv := A.ref.V_open.preimage A.registered.solution.smooth.continuous
  have hc : Continuous (fun q => A.Y q 0) :=
    (EuclideanSpace.proj 0 : Target →L[ℝ] ℝ).continuous.comp A.registered.solution.smooth.continuous
  exact ((continuous_boost A).isOpen_inter_preimage hv isOpen_Iio).inter
    (isOpen_Ioo.preimage hc)

theorem margin_closed {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → M} {q : M}
    (ht : Tendsto f l (𝓝 q)) (hq : A.Y q ∈ A.ref.V) (hm : ∀ᶠ i in l, margin A (f i)) :
    margin A q := by
  have hv : A.Y ⁻¹' A.ref.V ∈ 𝓝 q :=
    (A.ref.V_open.preimage A.registered.solution.smooth.continuous).mem_nhds hq
  have hb := ((continuous_boost A).continuousAt hv).tendsto.comp ht
  have hc : Continuous (fun q => A.Y q 0) :=
    (EuclideanSpace.proj 0 : Target →L[ℝ] ℝ).continuous.comp A.registered.solution.smooth.continuous
  exact ⟨isClosed_Icc.mem_of_tendsto hb (hm.mono fun _ h => h.1),
    hm.exists.choose_spec.2.1,
    isClosed_Icc.mem_of_tendsto (hc.continuousAt.tendsto.comp ht) (hm.mono fun _ h => h.2.2.1),
    le_of_tendsto ((continuous_speed A).continuousAt.tendsto.comp ht) (hm.mono fun _ h => h.2.2.2)⟩

abbrev Lift (B : Branch A a) (P : Model → M) (h : Model → ℝ) :=
  Crossing.Conclusion A.registered p.R p.Cb (a-p.lower) (9/8) (5*p.C₀)
    (shift p B.P) (shift p B.h) P h

theorem radius_data (B : Branch A a) : Radius p.R p.Cb (a-p.lower) (p.upper-p.lower) := by
  have ht : a ∈ Icc p.b₀ 0 := Ico_subset_Icc_self B.start
  have hl := (le_max_left (-p.ℓ) (-p.c)).trans ht.1
  refine ⟨p.R_pos,p.Cb_pos,⟨sub_nonneg.mpr (by rw [p.lower_terminal A.terminal]; exact hl),
    sub_lt_sub_right (by rw [p.upper_terminal A.terminal]; exact B.start.2) _⟩,?_⟩
  rw [Branch.radius_eq (A := A)]
  exact (half_pos p.R_pos).trans_le (p.radius_bounds ht).1

theorem edge_margin (B : Branch A a) (hB : ∀ z ∈ p.E a, margin A (B.P z))
    {P : Model → M} {h : Model → ℝ} (L : Lift B P h) {z : Model}
    (hz : z ∈ Crossing.edgeDomain (a-p.lower) (p.upper-p.lower)
      (radius p.R p.Cb (p.upper-p.lower))) :
    margin A (P z) := by
  have hc := (L.continuous z hz).mono Crossing.graph_subset_edge
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (Crossing.edge_closure (radius_data B) hz)
  refine margin_closed hc.tendsto (A.setup.subV (L.data z hz).r1.mem) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [L.old hy]
  exact hB _ ((dom_iff (A := A) _).mp hy)

theorem rim_strict (B : Branch A a) (hB : ∀ z ∈ p.E a, margin A (B.P z))
    {P : Model → M} {h : Model → ℝ} (L : Lift B P h) (x : X)
    (hx : x ∈ closedBall (0:X) (radius p.R p.Cb (p.upper-p.lower) (a-p.lower))) :
    P (a-p.lower,x) ∈ strict A := by
  have hz := Crossing.edge_mem (T := p.upper-p.lower) hx
  have hm := edge_margin B hB L hz
  refine ⟨⟨A.setup.subV (L.data _ hz).r1.mem,
    hm.1.2.trans_lt (hm.2.1.trans_lt (by norm_num))⟩,
    lt_of_lt_of_le (by norm_num) hm.2.2.1.1,?_⟩
  rw [Y,L.value _ hz,Einstein.point_time]
  exact L.negative x hx

end Infimum
end TerminalSetting
end Curvature.Registration
