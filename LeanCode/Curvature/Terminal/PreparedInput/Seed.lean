import Curvature.Optical.InitialCap.Cauchy
import Curvature.Terminal.PreparedInput.Strip

/-!
# The seed and the two phases of a prepared input

Definition 131.19, `st:fm198-2:prepared`, the seed `U`, the phases `p_-(x,ω) = U(x,ω)` and
`p_+(x,ω) = -U(x,-ω)`, and the sign conventions. The estimates hold at every size, zero included.
With `q_τ(x,ω) = τU(x,τω)` the phase `p_σ` is `q_{-σ}`. The prescribed normal derivative for the
evolution with sign `σ` is `-σ|d_xp_σ|` in the physical metric.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Initial
open Angular (Sphere)
open Annulus (CutoffInput Parameters)
open Optical (Dx Dxx)
open Optical.InitialCap (reflected signed_formula)
open Optical.NormalData (Sign signed plus minus signs column ChartBounds)
open Parabolic.Graph (Ambient)
open RicciCoordinates (form)
open StripSelection (Frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The opposite sign. -/
def opposite (σ : Sign) : Sign := ⟨-σ.val,by
  rcases signs σ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg 1)⟩

theorem opposite_plus : opposite plus = minus := rfl

theorem opposite_minus : opposite minus = plus := Subtype.ext (neg_neg (1:ℝ))

namespace PreparedInput
variable {P : InputChoices p} (D : PreparedInput P)

/-! ### The seed -/

/-- On the open strip `U = x·ω + φ(u - x·ω)`. -/
theorem U_strip (w : Sphere) {x : Ambient} (hx : x ∈ D.strip w) :
    D.U (x,w) = ⟪x,w.val⟫ + P.spatial.φ x * (D.time (x,w) - ⟪x,w.val⟫) := by
  rw [strip_inside] at hx
  exact CutoffData.U_inside P.spatial D.graph hx

/-- Outside the open strip `U = x·ω`. -/
theorem U_off (w : Sphere) {x : Ambient} (hx : x ∉ D.strip w) : D.U (x,w) = ⟪x,w.val⟫ := by
  rw [strip_inside] at hx
  exact CutoffData.U_outside P.spatial D.graph hx

/-- The ball of radius `7/4` and the support of `φ` lie in every open strip. -/
theorem core_strip (w : Sphere) :
    ball (0:Ambient) (7/4) ⊆ D.strip w ∧ tsupport P.spatial.φ ⊆ D.strip w := by
  have h : ball (0:Ambient) (7/4) ⊆ D.strip w := by
    rw [strip_inside]
    exact P.seed.margin D.input D.strip_small Frame.standard w
  have hs : Function.support P.spatial.φ ⊆ closedBall (0:Ambient) (3/2) := fun x hx => by
    rw [mem_closedBall_zero_iff]
    exact (lt_of_not_ge fun hh => hx (P.spatial.zero x hh)).le
  exact ⟨h,((closure_minimal hs isClosed_closedBall).trans
    (closedBall_subset_ball (by norm_num))).trans h⟩

/-- The seed is jointly smooth on `ℝ³ × S²`. -/
theorem U_smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ D.U :=
  P.seed.smooth D.input D.strip_small Frame.standard

/-- The inverse time is jointly smooth on the union of the open strips. -/
theorem time_smooth : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ D.time {z | z.1 ∈ D.strip z.2} := by
  have h := P.seed.joint D.input D.strip_small Frame.standard
  have he : {z : Ambient × Sphere | z.1 ∈ D.strip z.2} = D.graph.interiorSet := by
    ext z
    rw [mem_setOf,strip_inside]
    rfl
  rw [he]
  exact h

/-- At size zero the graph is affine, `f_ω(s,y) = s`, and `U = x·ω` everywhere. -/
theorem U_zero (hz : D.ε = 0) : (∀ x w, D.U (x,w) = ⟪x,w.val⟫) ∧
    ∀ w, ∀ s ∈ Icc (-2:ℝ) 2, ∀ y, D.height w s y = s := by
  obtain ⟨h₁,h₂⟩ := P.seed.affine D.input D.strip_small Frame.standard hz
  exact ⟨fun x w => congrFun h₂ (x,w),fun w s hs y => h₁ w (s,_) ⟨hs,trivial⟩⟩

/-- For positive size `U` is the cutoff of `st:fm057-2:cutoff-data` on every maximal incoming chart
of the auxiliary pair. The constant certifying (A1) for the chart is arbitrary. -/
theorem U_chart (hp : 0 < D.ε) (w : Sphere)
    (G : CutoffData.Chart (p := p) ⟨D.input,hp⟩ w) : G.U P.spatial = fun x => D.U (x,w) :=
  P.seed.chart_agreement D.input D.strip_small Frame.standard hp w G

/-- The Cartesian derivative estimates on the shell and outside the core for positive size, with
the constants fixed before the input. -/
theorem buffer (hp : 0 < D.ε) : CartesianBuffer.Result D.graph P.spatial
    (OverlapCylinder.K P.seed.strip) D.ε P.witness.buffer.C (P.witness.buffer.C' P.spatial) :=
  P.witness.buffer.estimates P.spatial D.input hp D.size_mem.2.2.2.1
    (P.seed.strip.uniform D.input D.strip_small) Frame.standard

/-- The conclusions of the selected geometry theorem for positive size. The seed of that theorem
is `U`. -/
theorem geometry (hp : 0 < D.ε) (B : Frame) :
    SelectedGeometry.Result P.witness.base P.witness.graphs D.input
      ⟨hp,D.size_mem.2.2.2.2.1⟩ B ∧
    SelectedGeometry.seed P.witness.base P.witness.graphs D.input
      ⟨hp,D.size_mem.2.2.2.2.1⟩ B = D.U :=
  ⟨SelectedGeometry.result _ _ _ _ _,(D.U_basis B).symm⟩

/-- The physical seed theorem at every size, for the physical and the auxiliary metric. -/
theorem seed : PhysicalSeed.Result D.g₀ D.auxMetric D.U (P.witness.base.C * D.ε) :=
  P.witness.base.all_sizes D.input D.seed_small Frame.standard

/-! ### The phases -/

/-- The initial phases `p_-(x,ω) = U(x,ω)` and `p_+(x,ω) = -U(x,-ω)`. -/
def phase (σ : Sign) : Inversion.Seed := signed (reflected D.U) σ

theorem phase_minus (x : Ambient) (w : Sphere) : D.phase minus (x,w) = D.U (x,w) :=
  congrFun (Optical.InitialCap.ordered_phases D.U).2 (x,w)

theorem phase_plus (x : Ambient) (w : Sphere) : D.phase plus (x,w) = -D.U (x,-w) :=
  congrFun (Optical.InitialCap.ordered_phases D.U).1 (x,w)

/-- With `q_τ(x,ω) = τU(x,τω)` the phase `p_σ` is `q_{-σ}`. -/
theorem phase_signed (σ : Sign) : D.phase σ = Inversion.p D.U (opposite σ) ∧
    ∀ (τ : Sign) x w, Inversion.p D.U τ (x,w) =
      τ.val * D.U (x,if τ.val = 1 then w else -w) := by
  refine ⟨?_,fun τ x w => signed_formula D.U τ x w⟩
  rcases signs σ with rfl | rfl
  · rw [opposite_plus,phase,(Optical.InitialCap.ordered_phases D.U).1,Inversion.p,
      Optical.NormalData.signed_minus]
    rfl
  · rw [opposite_minus,phase,(Optical.InitialCap.ordered_phases D.U).2,Inversion.p,
      Optical.NormalData.signed_plus]

/-- The bounds for both phases at every size. The spatial gradient has pairing at least `1/2` with
`ω` and length in `[3/4,5/4]`. The map `x ↦ (p_σ,d_ωp_σ)` is a diffeomorphism, with differential
bounds two in both directions for the Euclidean and the physical metric. -/
theorem phase_estimates (σ : Sign) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (D.phase σ) ∧
    (∀ x w, 1/2 ≤ Dx (D.phase σ) w x w.val) ∧
    (∀ w x, ‖Dx (D.phase σ) w x‖ ∈ Icc (3/4:ℝ) (5/4)) ∧
    (∀ w x, ‖Dxx (D.phase σ) w x‖ ≤ Optical.PreparedInitial.M₀ D.U) ∧
    ChartBounds (D.phase σ) 2 ∧ SignedChart.MetricBounds D.g₀ (D.phase σ) 2 := by
  have h := D.seed
  rw [(D.phase_signed σ).1]
  have hs := h.signed (opposite σ)
  refine ⟨hs.smooth,fun x w => ?_,hs.gradient,hs.hessian,hs.charts,h.estimates _⟩
  have hp := SelectedBase.sign_inner h (opposite σ) w x
  rwa [Inversion.q,real_inner_comm,Optical.NormalData.column_apply] at hp

/-- The length `|d_xp_σ|` in the physical metric. -/
def speed (σ : Sign) (w : Sphere) (x : Ambient) : ℝ :=
  √(form (D.g₀ x)⁻¹ (column (Dx (D.phase σ) w x)) (column (Dx (D.phase σ) w x)))

/-- The prescribed normal derivative `-σ|d_xp_σ|` for the evolution with sign `σ`. -/
def normalDerivative (σ : Sign) (w : Sphere) (x : Ambient) : ℝ := -σ.val * D.speed σ w x

/-- The length is bounded below, and the initial values satisfy the null condition. -/
theorem speed_bounds (σ : Sign) (w : Sphere) (x : Ambient) :
    3/(4*√2) ≤ D.speed σ w x ∧ -(D.normalDerivative σ w x)^2 + (D.speed σ w x)^2 = 0 := by
  refine ⟨?_,PhysicalSeed.null (g := D.g₀) (u := reflected D.U) σ⟩
  have h := D.seed.speed (opposite σ) w x
  rwa [Inversion.c,Inversion.square,Inversion.q,← (D.phase_signed σ).1] at h

/-- On every normal slab with initial metric `g₀` and initial phase `p_+` the future normal
derivative of the phase with sign `σ` is the prescribed one. -/
theorem normalDerivative_prescribed {B : Optical.NormalBounds} (N : Optical.NormalData B)
    (ha : N.a = D.phase plus) (hg : ∀ x, N.g (0,x) = D.g₀ x) {σ : Sign} {J : Set ℝ}
    {V : Optical.NormalData.Family} (hV : N.Phase σ J V) (w : Sphere) (x : Ambient) :
    N.Tu J V 0 x w = D.normalDerivative σ w x := by
  rw [PhysicalSeed.prescribed N hV hg w x,ha,phase,(Optical.InitialCap.ordered_phases D.U).1]
  rfl

end PreparedInput
end Curvature.Terminal
