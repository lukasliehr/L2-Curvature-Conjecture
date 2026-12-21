import Curvature.Registration.TerminalInfimum.Reach

/-!
# The branch on the closed interval, in original time

For `st:fd034-2:terminal-infimum`, undo the affine change of clock
simultaneously in the coordinates, causal test and graph bounds.
The domain includes the lower time and uses strict spatial radius.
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

/-- A lift reaching the initial face of the physical slab. -/
structure ClosedBranch (A : TerminalSetting d) where
  short : p.ℓ ≤ p.c
  P : Model → M
  h : Model → ℝ
  sectionOn : SectionOn t A.Y P h (p.Eplus p.b₀)
  registration : ∃ W, R1 I g t A.Y A.ref.G A.ref.ν A.setup.U₁ W ∧ MapsTo P (p.Eplus p.b₀) W
  cap : ∀ x : X, ‖x‖ < p.R → P (0,x) = (d.capInverse x).val
  terminal : ∀ x : X, ‖x‖ < p.R → h (0,x) = 0
  margin : ∀ z ∈ p.Eplus p.b₀, Infimum.margin A (P z)
  image : MapsTo (A.Y ∘ P) (p.Eplus p.b₀) p.Q₁

namespace Infimum

theorem ball_shift (A : TerminalSetting d) (a : ℝ) :
    MapsTo (fun z : Model => (z.1-p.lower,z.2)) (p.Eplus a)
      (ballDomain (a-p.lower) (p.upper-p.lower) (radius p.R p.Cb (p.upper-p.lower))) := by
  intro z hz
  change z.1 - p.lower ∈ Icc (a-p.lower) (p.upper-p.lower) ∧
    ‖z.2‖ < radius p.R p.Cb (p.upper-p.lower) (z.1-p.lower)
  rw [Branch.radius_eq (A := A),p.upper_terminal A.terminal]
  exact ⟨⟨sub_le_sub_right hz.1.1 _,sub_le_sub_right hz.1.2 _⟩,hz.2⟩

theorem unshift_r1 {W : Set M}
    (hw : R1 I g (d.physical.shift.clock t) A.Y A.ref.G A.ref.ν A.setup.U₁ W) :
    R1 I g t A.Y A.ref.G A.ref.ν A.setup.U₁ W := by
  refine ⟨hw.openSet,fun q hq => ?_⟩
  have H := hw.atPoint q hq
  refine ⟨H.mem,H.invertible,H.metric,fun v hv => H.future v ⟨hv.1,?_⟩⟩
  rw [d.physical.shift.d_clock d.physical.space.slab.clock,
    show d.physical.shift.slope = 1 from rfl,one_smul]
  exact hv.2

theorem close (B : Branch A p.b₀) (hl : p.ℓ ≤ p.c) (hB : Improved B)
    {P : Model → M} {h : Model → ℝ} (L : Lift B P h) : Nonempty (ClosedBranch A) := by
  have hc : Continuous (fun z : Model => (z.1-p.lower,z.2)) := by fun_prop
  have hm := ball_shift A p.b₀
  have he := L.toExtension.on_ball
  obtain ⟨W,hw,hW⟩ := L.neighborhood
  have htop (x : X) (hx : ‖x‖ < p.R) : (0,x) ∈ p.E p.b₀ :=
    ⟨⟨p.b₀_neg,le_rfl⟩,by simpa [CapParameters.r] using hx⟩
  refine ⟨⟨hl,unshift p P,unshift p h,⟨he.continuous.comp hc.continuousOn hm,
    he.height_continuous.comp hc.continuousOn hm,?_,?_⟩,
    ⟨W,unshift_r1 hw,hW.comp hm⟩,?_,?_,?_,?_⟩⟩
  · intro z hz
    have H := he.time _ (hm hz)
    exact sub_left_inj.mp (show t (unshift p P z)-p.lower = z.1-p.lower from H)
  · intro z hz
    exact he.value _ (hm hz)
  · intro x hx
    have H := L.old ((Branch.domain_iff (A := A) (0,x)).mpr (htop x hx))
    exact H.trans ((congrFun (unshift_shift p B.P) (0,x)).trans (B.cap x hx))
  · intro x hx
    have h₀ : (0:ℝ)-p.lower = p.upper-p.lower := by rw [p.upper_terminal A.terminal]
    change h (0-p.lower,x) = 0
    rw [h₀]
    exact L.terminal x (by simpa [radius] using hx)
  · exact fun _ hz => edge_margin B hB.1 L (Crossing.ball_subset_edge (hm hz))
  · intro z hz
    rw [← A.box]
    exact L.bounds.image (hm hz)

theorem closed (B : Branch A a) (hl : p.ℓ ≤ p.c)
    (hagree : ∀ {u v}, ∀ (C : Branch A u) (D : Branch A v) {z},
      z ∈ p.E u → z ∈ p.E v → C.P z = D.P z ∧ C.h z = D.h z)
    (himprove : ∀ u, ∀ C : Branch A u, Improved C) : Nonempty (ClosedBranch A) := by
  obtain ⟨b,⟨C⟩,hmin⟩ := least B hagree
  obtain ⟨hb,P,h,L⟩ := reaches C hl (himprove b C) hmin
  subst b
  exact close C hl (himprove _ C) L

end Infimum

namespace ClosedBranch

variable (B : ClosedBranch A)

theorem left (hz : z ∈ p.Eplus p.b₀) : A.Fc (B.P z) = z := B.sectionOn.left z hz

theorem time (hz : z ∈ p.Eplus p.b₀) : t (B.P z) = z.1 := B.sectionOn.time z hz

theorem value (hz : z ∈ p.Eplus p.b₀) :
    A.Y (B.P z) = Einstein.point (B.h z) z.2 := B.sectionOn.value z hz

include B in
theorem interval : J.carrier = Icc p.b₀ 0 := by
  rw [d.physical.interval,Infimum.lower_eq A.terminal B.short,p.upper_terminal A.terminal]

theorem height (hz : z ∈ p.Eplus p.b₀) : B.h z ∈ Icc (-(1/4)) 0 := by
  have h := (B.margin z hz).2.2.1
  rwa [B.value hz,Einstein.point_time] at h

theorem tilt (hz : z ∈ p.Eplus p.b₀) :
    Registration.tilt I g t A.Y A.ref.G A.ref.ν (B.P z) ∈ Icc 1 (1+p.L*(p.κ+p.η)) :=
  (B.margin z hz).1

theorem speed (hz : z ∈ p.Eplus p.b₀) :
    ‖mvfderiv I (spatial A.Y) (B.P z) (normalVelocity I g t (B.P z))‖ ≤ p.C₁ :=
  (B.margin z hz).2.2.2

include B in
theorem relative : ∃ U : Set Model, IsOpen U ∧ p.Eplus p.b₀ = U ∩ (J.carrier ×ˢ univ) := by
  refine ⟨{z | ‖z.2‖ < p.r z.1},isOpen_lt continuous_snd.norm
    (by unfold CapParameters.r; fun_prop),?_⟩
  ext z
  simp [CapParameters.Eplus,ballDomain,B.interval,and_comm]

end ClosedBranch
end TerminalSetting
end Curvature.Registration
