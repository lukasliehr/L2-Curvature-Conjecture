import Curvature.Angular.Frequency
import Curvature.Atoms.Setting.Arrays
import Curvature.Connection.Connection.Traces
import Curvature.ProductSlab.Coordinates
import Curvature.ProductSlab.PullbackFrame
import Curvature.ProductSlab.PullbackPhase

/-!
# The normal product and its labelled faces

Definition `st:fd156-1:product`. The metric `-n²dt² + g(t)` lives on the manifold `[0,S] × ℝ³`
with its two time faces and carries an adapted maximal vacuum Coulomb frame. All objects over a
closed interval `J ⊆ [0,S]` are pulled back along the inclusion `J × ℝ³ → [0,S] × ℝ³`, so that
connection matrices, frame derivatives and densities are the original ones at every point. A
face over J is a label `(σ,θ,c,[r,r'])` of a nonempty level of `w = -σ u_σ(·,θ)`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Optical.ReferenceCut

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- A closed interval of positive length in `[0,S]`. -/
structure Window (S : ℝ) where
  a : ℝ
  b : ℝ
  lt : a < b
  sub : Icc a b ⊆ Icc 0 S

/-- The interval as a time domain. -/
abbrev Window.J {S : ℝ} (W : Window S) : Time.Domain := Time.Domain.closedInterval W.lt

/-- The geometry of the normal product. The metric on `[0,S] × ℝ³` is `-n²dt² + g(t)`, where n is
the lapse of the time function and `g(t)` the metric of the slice. The frame is a smooth adapted
orthonormal frame with maximal slices whose first vector is the future normal T. -/
structure Framed (S : ℝ) where
  pos : 0 < S
  le_one : S ≤ 1
  G : BilinearField A (Time.Domain.closedInterval pos × Space)
  frame : Connection.Setting A G (cutClock (Time.Domain.closedInterval pos))
  product : ∀ q (u v : TangentSpace A q), G q u v =
    -(lapse A G (cutClock (Time.Domain.closedInterval pos)) q) ^ 2 * (dι q u).1 * (dι q v).1 +
      inducedField S₃ A (slice q.1) G q.2 (dι q u).2 (dι q v).2
  vacuum : frame.metric.Vacuum
  coulomb : frame.Coulomb

namespace Framed

variable {S : ℝ} (D : Framed S)

/-- The full time interval. -/
abbrev J : Time.Domain := Time.Domain.closedInterval D.pos

/-- The full interval as a window. -/
def full : Window S := ⟨0,S,D.pos,Subset.rfl⟩

/-- The metric of the slice at time t. -/
def g (t : D.J) : BilinearField S₃ Space := inducedField S₃ A (slice t) D.G

theorem riemannian (t : D.J) : IsRiemannian S₃ (D.g t) :=
  (product_temporal D.frame.metric D.frame.timelike).slice_metric t

/-- The Riemannian volume `dμ_t` of the slice at time t. -/
def μ (t : D.J) : Measure Space := (D.riemannian t).volumeMeasure b₃

variable (W : Window S)

theorem le : W.J.carrier ⊆ D.J.carrier := W.sub

/-- The time r of the window in the full interval. -/
abbrev time (r : W.J) : D.J := W.J.inclusion (D.le W) r

/-- The inclusion of `J × ℝ³` in the full product. -/
abbrev into : W.J × Space → D.J × Space := cut (D.le W)

theorem etale : Etale A A (D.into W) := cut_etale (D.le W)

/-- The metric on `J × ℝ³`. -/
abbrev metric : BilinearField A (W.J × Space) := inducedField A A (D.into W) D.G

/-- The adapted frame and its connection on `J × ℝ³`. -/
def setting : Connection.Setting A (D.metric W) (cutClock W.J) :=
  (D.etale W).setting D.frame transitions (product_levels W.J)

/-- The frame of a window is the frame of the product. -/
theorem setting_frame (q : W.J × Space) (μ : Fin 4) :
    mfderiv A A (D.into W) q ((D.setting W).e μ q) = D.frame.e μ (D.into W q) :=
  (D.etale W).frame_map D.frame transitions (product_levels W.J) q μ

/-- The lapse on `J × ℝ³`. -/
abbrev n (q : W.J × Space) : ℝ := lapse A (D.metric W) (cutClock W.J) q

/-- `J × ℝ³` is a temporal slab with slices `{r} × ℝ³`. -/
theorem slab : Coarea.TemporalSlab (V := Space) A (D.metric W) W.J (cutClock W.J)
    (fun _ => Space) slice :=
  product_temporal (D.setting W).metric (D.setting W).timelike

/-- The restricted slices carry the metrics `g(t)`. -/
theorem slice_metric (r : W.J) :
    inducedField S₃ A (slice r) (D.metric W) = D.g (D.time W r) := slice_cut (D.le W) r

/-- The spacetime measure `n dt dμ_t`, where dt is Lebesgue measure on the closed interval. -/
def vol : Measure (W.J × Space) :=
  ((volume.comap Subtype.val).bind fun r => (D.μ (D.time W r)).map (slice r)).withDensity
    fun q => ENNReal.ofReal (D.n W q)

variable {V : Type*}

/-- The norm of a function on the slice at time r for the measure `dμ_r`. -/
def norm [ENorm V] (p : ℝ≥0∞) (f : W.J × Space → V) (r : W.J) : ℝ≥0∞ :=
  eLpNorm (fun x => f (r,x)) p (D.μ (D.time W r))

/-- The norm in time of a function of time, with Lebesgue measure on the closed interval. -/
def timeNorm {S : ℝ} (W : Window S) (q : ℝ≥0∞) (F : W.J → ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm F q (volume.comap Subtype.val)

/-- The mixed norm `L^q_t L^p`. -/
def mixed [ENorm V] (q p : ℝ≥0∞) (f : W.J × Space → V) : ℝ≥0∞ := timeNorm W q (D.norm W p f)

/-- The norm `L^p(dV)`. -/
def total [ENorm V] (p : ℝ≥0∞) (f : W.J × Space → V) : ℝ≥0∞ := eLpNorm f p (D.vol W)

theorem setting_vacuum : (D.setting W).metric.Vacuum :=
  (D.etale W).vacuum_map D.frame (D.setting W) D.vacuum

theorem setting_coulomb : (D.setting W).Coulomb :=
  (D.etale W).coulomb_map D.frame (D.setting W) (D.setting_frame W) D.coulomb

end Framed

/-- The normal product with its signed phases. For each sign σ and each direction θ the function
`u_σ(·,θ)` is smooth on the full product with `T u_σ = -σ |du_σ|` and `|du_σ| > 0`. -/
structure Data (S : ℝ) extends Framed S where
  u : Sign → Sphere → Time.Domain.closedInterval pos × Space → ℝ
  smooth_u : ∀ σ θ, SmoothScalar A (u σ θ)
  slope_pos : ∀ σ θ q, 0 < Coarea.slope A G (cutClock (Time.Domain.closedInterval pos)) (u σ θ) q
  signed : ∀ σ θ q, mvfderiv A (u σ θ) q
    (normal A G (cutClock (Time.Domain.closedInterval pos)) q) =
      -σ.val * Coarea.slope A G (cutClock (Time.Domain.closedInterval pos)) (u σ θ) q

namespace Data

variable {S : ℝ} (D : Data S) (W : Window S) (σ : Sign) (θ : Sphere)

/-- The phase `u_σ(·,θ)` on `J × ℝ³`. -/
def phi (q : W.J × Space) : ℝ := D.u σ θ (D.into W q)

/-- The function `w = -σ u_σ(·,θ)` on `J × ℝ³`. -/
abbrev w : W.J × Space → ℝ := Coarea.oriented σ.val (D.phi W σ θ)

/-- Every phase of the pair is a signed phase on every window. -/
theorem phase : Coarea.SignedPhase (V := Space) A (D.metric W) W.J (cutClock W.J)
    (fun _ => Space) slice σ.val (D.phi W σ θ) :=
  (D.etale W).signed (V := Space) (P := fun _ : D.J => Space) (j := slice)
    ⟨product_temporal D.frame.metric D.frame.timelike,D.frame.clock,D.smooth_u σ θ,σ.property,
      D.slope_pos σ θ,D.signed σ θ⟩ (D.slab W)

/-- The null setting of the levels of w. -/
theorem null : Coarea.NullSetting (V := Space) A (D.metric W) W.J (cutClock W.J)
    (fun _ => Space) slice (D.w W σ θ) := (D.phase W σ θ).null

end Data

/-- A face over a window is a label `(σ,θ,c,[r,r'])` with `r < r'`, `[r,r'] ⊆ J` and nonempty level
`w = c` over `[r,r']`. -/
structure Face {S : ℝ} (D : Data S) (W : Window S) where
  σ : Sign
  θ : Sphere
  c : ℝ
  r : ℝ
  r' : ℝ
  lt : r < r'
  sub : Icc r r' ⊆ Icc W.a W.b
  nonempty : ∃ q : W.J × Space, D.w W σ θ q = c ∧ q.1.val ∈ Icc r r'

namespace Face

variable {S : ℝ} {D : Data S} {W : Window S} (H : Face D W) {V : Type*}

/-- The set `H = {w = c, r ≤ t ≤ r'}`. -/
def carrier : Set (W.J × Space) := {q | D.w W H.σ H.θ q = H.c ∧ q.1.val ∈ Icc H.r H.r'}

/-- The region `{w ≤ c, r ≤ t ≤ r'}`. -/
def region : Set (W.J × Space) := {q | D.w W H.σ H.θ q ≤ H.c ∧ q.1.val ∈ Icc H.r H.r'}

/-- The time interval of the face as a window. -/
def window : Window S := ⟨H.r,H.r',H.lt,H.sub.trans W.sub⟩

/-- The null setting of the phase of the face. -/
theorem null : Coarea.NullSetting (V := Space) A (D.metric W) W.J (cutClock W.J)
    (fun _ => Space) slice (D.w W H.σ H.θ) := D.null W H.σ H.θ

/-- The measure `n dt dA_t` on the face, as a measure on `J × ℝ³`. -/
def measure : Measure (W.J × Space) :=
  ((H.null.nuL H.c).map Subtype.val).restrict {q | q.1.val ∈ Icc H.r H.r'}

/-- The unit normal `σ ∇u_σ/|du_σ|` of the sections. -/
def N (q : W.J × Space) : TangentSpace A q := H.null.N q

/-- The generator `ℓ = T + σ N_σ`. -/
def L (q : W.J × Space) : TangentSpace A q := H.null.L q

/-- The length `|∇_P f|` of the gradient along the sections. -/
def screen (f : W.J × Space → ℝ) (q : W.J × Space) : ℝ := H.null.angularLength f q

/-- The derivative `ℓ f` along the generator. -/
def ray (f : W.J × Space → ℝ) (q : W.J × Space) : ℝ := mvfderiv A f q (H.L q)

/-- The norm `L^p(H)` for the measure of the face. -/
def norm [ENorm V] (p : ℝ≥0∞) (f : W.J × Space → V) : ℝ≥0∞ := eLpNorm f p H.measure

end Face
end Curvature.ProductSlab
