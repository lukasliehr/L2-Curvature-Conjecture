import Curvature.AngularCutoff.Rotation.Arrays
import Curvature.AngularCutoff.Rotation.Frames
import Curvature.AngularCutoff.Translated
import Curvature.Optical.Planar.Norms
import Curvature.Strategy.Framed.Basic
import Curvature.Strategy.Provisional.CapSection
import Curvature.Strategy.Provisional.Normal
import Curvature.Strategy.Provisional.Ordinary.OrdinaryBounds
import Curvature.Strategy.Provisional.Ordinary.PlanarFace

/-!
# Data for translated-patch alignment on a slab of positive length

Definition `st:fd115-3:data` for `0 < S ≤ 1`. The product, its adapted frame and the two phases
form the background. The optical labels `(v_σ,d_ωv_σ)` and the graph labels are the label charts of
the transported datum. The faces carry the planar setting of `st:planar:setting` in the graph
labels, and all rows are the norms of `st:planar:norms`. The smooth fields are continuous up to the
caps, so that essential suprema over a face or a ray are written as suprema.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt identifyPlane)
open AngularCutoff.Rotation (arrayL2 arrayD)
open AngularCutoff.Rotation.FrameChart (metricD)
open AngularCutoff.Translated (graphCutoff ambientCutoff)
open Bel (ChartPoint ChartSpace)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Optical.AngularGeometry
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event Sign plus minus)
open Sharp.Frame (SlabField)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

/-! ### The background -/

/-- The norm in `L^q(Σ_t)` of the Euclidean length of an array of functions. -/
def sliceNorm (B : Lapse.Fields S) {ι : Type*} [Fintype ι] (t : ℝ) (q : ℝ≥0∞)
    (U : ι → ChartPoint → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => √(∑ i, U i (t,x) ^ 2)) q (B.leaf t)

/-- The spatial connection arrays `(A_j)_{li} = 𝐠(𝐃_{E_j}E_i,E_l)` with the index `(j,l,i)`. -/
def spatialArray (B : Lapse.Fields S) (I : Fin 3 × Fin 3 × Fin 3) : ChartPoint → ℝ :=
  B.conn I.1.succ I.2.1.succ I.2.2.succ

/-- The temporal connection array `(A_0)_{li} = 𝐠(𝐃_TE_i,E_l)` with the index `(l,i)`. -/
def temporalArray (B : Lapse.Fields S) (I : Fin 3 × Fin 3) : ChartPoint → ℝ :=
  B.conn 0 I.1.succ I.2.succ

/-- A smooth maximal vacuum product on `[0,S] × ℝ³` with a spatial orthonormal frame and the two
phases `Tu_σ = -σ|∇u_σ|`. -/
structure Background (Λ S : ℝ) extends Framed S where
  time : S ≤ 1
  one_ratio : 1 ≤ Λ
  lapse : ∀ y ∈ slab S, n y ∈ Icc (1/2:ℝ) 1
  compared : Compared toFramed Λ
  vacuum : toFramed.Vacuum
  maximal : toFramed.Maximal
  phases : PhasePair toFramed

namespace Background

variable (B : Background Λ S)

/-- The transported datum of the two phases. -/
def datum : TransportedDatum S := B.phases.transported B.time B.vacuum B.maximal

theorem uniform : UniformDatum B.datum Λ where
  one := B.one_ratio
  lapse t ht x := B.lapse (t,x) ⟨ht,mem_univ _⟩
  comparison t ht x v := B.compared (t,x) ⟨ht,mem_univ _⟩ v

variable (σ : Sign) (θ : Sphere) (v : planeAt θ)

/-- The angular derivative `W = d_ωN[v]` at a fixed point of the slab. -/
def W (p : Event) : Space := angularD (fun ν => B.datum.V σ p ν) θ v

/-- The angular derivative `C_v = Π(d_ωχ[v])Π` of the second form extended by projection. -/
def shear : SlotField 2 := fun p =>
  two ((B.datum.phase σ).dchi p θ ((identifyPlane θ).symm v))

/-- The derivative `𝐃W` as a covariant tensor, with the direction in the first slot. -/
def gradientW : SlotField 2 := fun p => two ((B.datum.slab.metric p).comp
  (B.datum.slab.cov p fun q => (B.datum.phase σ).W q θ ((identifyPlane θ).symm v)))

/-- The length of `𝐃W` for `𝐠 + 2T♭⊗T♭` in both slots. -/
def lengthW (p : Event) : ℝ := PhaseSlab.size B.datum.slab p (B.gradientW σ θ v p)

/-- The angular derivative `d_ωb[v]` of the null lapse. -/
def lapseRate (p : Event) : ℝ := angularD (fun ν => B.datum.b σ p ν) θ v

end Background

/-! ### The norms on a face -/

section Face
variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {C : FaceChart T σ θ} {c : ℝ}

/-- The conditions (P1)-(P4) of `st:planar:setting` with constant K on the face of level c in the
labels of the chart. The metric is the section metric and the connection is `D_t = ∇^P_{nL}`. The
frame is any smooth parallel frame with these bounds, and its values at time zero are free. -/
structure FaceSetting (C : FaceChart T σ θ) (c K : ℝ) where
  A : Planar.Geometry K S
  coordinates : A.Coordinates
  metric : ∀ t ∈ Icc 0 S, ∀ y v w : R₂, (A.P t).g y v w = C.metric (t,(c,y)) (0,v) (0,w)
  connection : ∀ t ∈ Icc 0 S, ∀ y v w : R₂, (A.P t).g y (A.B (t,y) v) w =
    T.slab.n (C.face c (t,y)) *
      chiField T σ θ (C.face c (t,y)) ![C.push (t,(c,y)) v,C.push (t,(c,y)) w]

/-- The planar setting of the prefix, whose frame starts from `γ(0)^{-1/2}∂_y`, is an instance. -/
def FaceSetting.ofPlanar (Q : C.PlanarSetting c K) : FaceSetting C c K :=
  ⟨Q.A,Q.coordinates,Q.metric,Q.connection⟩

variable (Q : FaceSetting C c K) {k : ℕ}

/-- The identity `∇̸(nF) = D_tP + G` in distributions on the open interval for the parallel
components, with Borel fields and `E(P) + 𝒫(G) ≤ M`. The derivative index comes first. -/
structure FaceSetting.Splitting (p : Profiles) (F : SlotField k) (M : ℝ)
    (P G : SlabField 0 (k+1)) : Prop where
  borel : ∀ ij, Measurable fun z => Tensor.components Sharp.Frame.basis 0 (k+1) (P z) ij
  borel_error : ∀ ij, Measurable fun z => Tensor.components Sharp.Frame.basis 0 (k+1) (G z) ij
  equation : Sobolev.HasWeakDeriv volume (Sharp.openSlab S) [(1,0)] (Q.A.entries P)
    (Q.A.entries ((fun z => Sharp.Frame.spatialGradient (Q.A.P z.1)
      (fun y => C.planeField c (fun q => T.slab.n q • F q) (z.1,y)) z.2) - G))
  bound : Q.A.energy P + Planar.Bands.P₂ p (Q.A.toSlab Q.coordinates.density) G ≤
    ENNReal.ofReal M

/-- A splitting for the planar setting of the prefix is one for the present setting. -/
theorem FaceSetting.Splitting.ofPlanar {Q : C.PlanarSetting c K} {p : Profiles} {F : SlotField k}
    {M : ℝ} {P G : SlabField 0 (k+1)} (H : Q.Splitting p F M P G) :
    (FaceSetting.ofPlanar Q).Splitting p F M P G :=
  ⟨H.borel,H.borel_error,H.equation,H.bound⟩

/-- The energy `E(F)` on the face of a field of the slab. -/
def faceE (F : SlotField k) : ℝ≥0∞ := Q.A.energy (C.planeField c F)

/-- The ray norm `Q(F) = ‖F‖_{L^∞_yL²_t}` on the face. -/
def faceQ (F : SlotField k) : ℝ≥0∞ := Q.A.Q (C.planeField c F)

/-- The norm of `F(0)` in `H^{1/2}(P₀)`. -/
def faceHalf (F : SlotField k) : ℝ≥0∞ :=
  Planar.fractional Q.A.initialLeaf (1/2) fun y => C.planeField c F (0,y)

/-- The supremum of a function over the closed face. -/
def faceSup (C : FaceChart T σ θ) (c : ℝ) (f : Event → ℝ) : ℝ≥0∞ :=
  ⨆ q ∈ Icc 0 S ×ˢ (univ : Set R₂), ENNReal.ofReal |f (C.face c q)|

/-- The first row of item 3, `E(χ)+E(ζ)+E(κ)+E(κ̄)+E(k_P)+E(d)+Q(χ)+Q(d)`. -/
def ordinaryRow : ℝ≥0∞ :=
  faceE Q (chiField T σ θ) + faceE Q (zetaField T σ θ) + faceE Q (kappaField T σ θ) +
    faceE Q (kappaBarField T σ θ) + faceE Q (secondField T σ θ) + faceE Q (defectField T σ θ) +
      faceQ Q (chiField T σ θ) + faceQ Q (defectField T σ θ)

end Face

/-- **Definition** `st:fd115-3:data` for `0 < S ≤ 1`. The connection rows hold on every slice. The
optical labels are the global charts `(v_σ,d_ωv_σ)`, whose differential and inverse differential
have norm at most `K`, that is their metrics are `K²`-comparable. The graph labels are the
projections onto `ω^⊥` of the initial points of the rays. -/
structure SlabData (p : Profiles) (K Λ S η : ℝ) extends Background Λ S where
  one : 1 ≤ K
  range : η ∈ Icc (0:ℝ) 1
  spatial : ∀ t ∈ Icc 0 S, sliceNorm toFields t 2 (spatialArray toFields) +
    sliceNorm toFields t 2 (toFields.d (spatialArray toFields)) ≤ ENNReal.ofReal (2*K*η)
  temporal : ∀ t ∈ Icc 0 S, sliceNorm toFields t 4 (temporalArray toFields) +
    sliceNorm toFields t 2 (toFields.d (temporalArray toFields)) ≤ ENNReal.ofReal (2*K*η)
  labels : LabelCharts toBackground.uniform
  optical : ∀ (σ : Sign) (θ : Sphere), (labels.angularChart σ θ).Comparison (K^2)
  seed : Space × Sphere → ℝ
  smooth_seed : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ seed
  seed_minus : ∀ (x : Space) (θ : Sphere), phases.u minus (0,x,θ) = seed (x,θ)
  seed_plus : ∀ (x : Space) (θ : Sphere), phases.u plus (0,x,θ) = -seed (x,-θ)
  slope : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (y : R₂),
    ‖fderiv ℝ (fun y => ⟪θ.val,labels.graph σ θ 0 (c,y)⟫) y‖ ≤ K
  cap_metric : (⨆ x, ENNReal.ofReal (√(∑ I : Fin 3 × Fin 3, (g (0,x) (Sobolev.axis I.1)
      (Sobolev.axis I.2) - if I.1 = I.2 then 1 else 0) ^ 2))) +
    (arrayL2 (metricD fun x => g (0,x)) + arrayL2 (arrayD (metricD fun x => g (0,x)))) ≤
      ENNReal.ofReal (K*η)
  cap_limit : Tendsto (fun x => g (0,x)) (cocompact Space)
    (𝓝 (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ))
  cap_normal : ∀ (σ : Sign) (θ : Sphere) (x : Space), |toBackground.datum.b σ (0,x) θ - 1| +
    ‖toBackground.datum.V σ (0,x) θ - σ.val • θ.val‖ ≤ K*η
  cap_hessian : ∀ (σ : Sign) (θ : Sphere) (x : Space),
    ‖PhaseSlab.roundH (fun ν => toBackground.datum.V σ (0,x) ν) θ‖ ≤ K
  planar : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), FaceSetting (labels.graphChart σ θ) c K
  ordinary : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), ordinaryRow (planar σ θ c) ≤ ENNReal.ofReal (K*η)
  splitting : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), ∃ P G,
    (planar σ θ c).Splitting p (chiField toBackground.datum σ θ) (K*η) P G
  bounded : ∀ (σ : Sign) (θ : Sphere) (v : planeAt θ), ‖v‖ = 1 → ∀ q ∈ slab S,
    toBackground.datum.slab.length q (toBackground.W σ θ v q) ≤ K
  angular : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 →
    (labels.graphChart σ θ).maxNorm c S (toBackground.lengthW σ θ v) +
      faceHalf (planar σ θ c) (toBackground.shear σ θ v) +
        faceSup (labels.graphChart σ θ) c (toBackground.lapseRate σ θ v) ≤ ENNReal.ofReal (K*η)

namespace SlabData

variable {p : Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The transported datum of the record. -/
abbrev T : TransportedDatum S := D.datum

/-- The graph chart of the phase, with the labels `(c,y)`. -/
abbrev chart : FaceChart D.T σ θ := D.labels.graphChart σ θ

/-- The point `X(t,y)` of the transported graph `v_σ = c`. -/
def X (t : ℝ) (y : R₂) : Space := D.labels.graph σ θ t (c,y)

/-- The height of the initial graph over `ω^⊥`. -/
def height (y : R₂) : ℝ := ⟪θ.val,D.X σ θ c 0 y⟫

/-- The four translated graph cutoffs `ϑ_m` with center `x₀`. -/
def cutoff (x₀ : Space) (m : ℕ) : R₂ → ℝ :=
  graphCutoff (D.labels.plane σ θ).repr.symm (D.height σ θ c) x₀ K Λ m

/-- The ambient cutoff `ϑ_x` with center `x₀`. -/
def ambient (_ : SlabData p K Λ S η) (x₀ : Space) : Space → ℝ := ambientCutoff x₀ K Λ

end SlabData
end Curvature.Optical.Alignment
