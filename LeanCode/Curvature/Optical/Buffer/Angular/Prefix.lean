import Curvature.Optical.Bootstrap.Prefix
import Curvature.Optical.Buffer.Angular.SameSlab
import Curvature.Optical.Buffer.PreparedSeed
import Curvature.Optical.FixedFace.Broad.Direction
import Curvature.Optical.InitialCap.Angular

/-!
# Common input for buffered angular transport

`st:fb093-1:angular-prefix`. The choices are fixed first: the cap seed with its strips and
witnesses, the buffer and exterior constants, the Fourier and heat profiles, the comparison
constants `K_s`, `K_b`, Λ, the cap threshold `η_*` and the constant `C_{r₀}`. The input then has a
prepared buffer with one second angular test on the cap (P), a sharp prefix (S) and the broad data
with two angular cap bounds (B). All records refer to the same normal product, orientation and
phases, which is expressed by the equality of their values on `[0,S] × ℝ³`.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry (SpherePhase)
open Bootstrap (Branch)
open FixedFace (BroadInputs FaceDirection)
open Initial.StripSelection (Frame)
open NormalData (Sign plus minus)
open NormalizedPhase (AngularBasis)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

/-- The choices of `st:fb093-1:angular-prefix` before the prefix. The cap seed and its strips share
the annulus witnesses, the rotation cover, the constants `C_data`, `C_p` and the improvement
witness, which are part of `Seed.Choices`. The provisional lapse threshold and the ordinary
witnesses are the functions `Lapse.provisionalThreshold Λ`, `ordinaryThreshold K_b Λ` and
`ordinaryCost K_b Λ`. -/
structure AngularChoices (p : Initial.Annulus.Parameters A) extends Preparation p where
  I₀ : ℝ
  cutoff : Sharp.Cutoff
  profiles : Heat.Profiles
  Ks : ℝ
  Kb : ℝ
  one_le_Ks : 1 ≤ Ks
  one_le_Kb : 1 ≤ Kb
  /-- The threshold `η_*` for the cap size, within the two tests in (P). -/
  capThreshold : ℝ
  threshold_pos : 0 < capThreshold
  threshold_le : capThreshold ≤ min p.η₁ seed.threshold
  /-- The constant `C_{r₀}` of the angular cap test. -/
  capCost : ℝ
  cost_pos : 0 < capCost

namespace AngularChoices

variable {p : Initial.Annulus.Parameters A} (P : AngularChoices p)

/-- `a_opt = 2√Λ`. -/
def opticalRatio : ℝ := 2*√P.par.Λ

/-- `r₂ = a_opt(3a_optR_*+1)+3`. -/
def supportRadius : ℝ := P.opticalRatio*(3*P.opticalRatio*P.R+1)+3

/-- `ρ₀ = a_opt(r₂+√Λ)`. -/
def labelRadius : ℝ := P.opticalRatio*(P.supportRadius+√P.par.Λ)

/-- `r₀ = 2a_optρ₀+1`, the radius of the angular cap test. -/
def capRadius : ℝ := 2*P.opticalRatio*P.labelRadius+1

end AngularChoices

variable {p : Initial.Annulus.Parameters A}

/-- **Definition** `st:fb093-1:angular-prefix`. -/
structure AngularPrefix (P : AngularChoices p) (S h η : ℝ) where
  time : S ∈ Ioc (0:ℝ) 1
  size : η ∈ Ioc (0:ℝ) 1
  chart : h ∈ Icc 0 (min (P.Kb*η) (1/1000))
  /-- (P). The prepared buffer with its cap datum, seed, cutoffs, frame and exterior data. -/
  buffer : PreparedBuffer P.toPreparation S h η P.I₀
  /-- The actual size a of the cap is at most `η_*` and η. -/
  capSize : buffer.cap.d.η.toReal ≤ min P.capThreshold η
  /-- The second angular derivative test on the sections `{U₀(·,ω) = v}` within `|x| < r₀`. -/
  angularTest : let C := InitialCap.seedSlice P.seed buffer.cap buffer.cap_size Frame.standard
    ∀ (θ : Sphere) (v : ℝ) (T : InitialCap.Section C.u θ v),
      T.two (C.angularLength θ) (ball 0 P.capRadius) ≤
        ENNReal.ofReal (P.capCost*buffer.cap.d.η.toReal)
  /-- (S). The four fields of the sharp prefix at `K_s`. -/
  sharp : Bootstrap.Prefix P.cutoff P.profiles P.Ks h η S
  /-- (B). The slab and face record at `(K_b,Λ,S,h,η)`. -/
  broad : BroadInputs P.Kb P.par.Λ S h η
  /-- The broad record has the metric of the buffer on `[0,S] × ℝ³`. -/
  product : SameSlab broad.slab.product buffer.slab
  /-- The angle independent frame of the broad record is the one of the buffer. -/
  frame : ∀ t ∈ Icc 0 S, ∀ (x : Space) (i : Fin 4),
    broad.slab.frame (t,x) i = buffer.frame.vec i (t,x)
  /-- The signed phases of the broad record are `u₋` and `u₊`. -/
  phases : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
    broad.u minus (t,x,θ) = buffer.u (t,x,θ) ∧ broad.u plus (t,x,θ) = buffer.plus (t,x,θ)
  /-- The chart seed is `a_ch(x,ω) = -U₀(x,-ω)`. -/
  seed : ∀ (x : Space) (θ : Sphere),
    broad.seed (x,θ) = -P.seed.U buffer.cap buffer.cap_size Frame.standard (x,-θ)
  /-- The sharp prefix has the lapse, metric, orientation and signed phases of the broad record. -/
  sharpLapse : ∀ σ w₀, ∀ t ∈ Icc 0 S, ∀ x : Space,
    ((sharp.positive time.1).branch σ w₀).d.ambient.n (t,x) = broad.slab.n (t,x)
  sharpMetric : ∀ σ w₀, ∀ t ∈ Icc 0 S, ∀ x : Space,
    ((sharp.positive time.1).branch σ w₀).d.ambient.h t x = broad.slab.g (t,x)
  sharpOrientation : ∀ σ w₀, ∀ t ∈ Icc 0 S, ∀ x : Space,
    ((sharp.positive time.1).branch σ w₀).o.fibre (t,x) = (broad.slab.frame (t,x)).orientation
  sharpPhase : ∀ (σ : Sign) (w₀ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space,
    ((sharp.positive time.1).branch σ w₀).u (t,x) = broad.u σ (t,x,w₀)
  /-- `normalCap` and `angularCap` on the initial section of each face of `u₋`. -/
  angularCaps : ∀ (θ : Sphere) (z : ℝ) (a : AngularBasis θ) (e : planeAt θ) (he : ‖e‖ = 1),
    let I : FaceDirection P.Kb P.par.Λ S h η :=
      { broad with σ := minus, θ := θ, level := z, a := a, v := e, unit := he }
    I.capNorm ⊤ .W ≤ ENNReal.ofReal P.Kb ∧
      I.capNorm ⊤ .p + (I.capNorm 2 .C + I.capNorm 2 .Z) ≤ ENNReal.ofReal (P.Kb*η)

end Curvature.Optical.Buffer
