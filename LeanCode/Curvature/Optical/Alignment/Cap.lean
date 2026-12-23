import Curvature.Optical.Alignment.Data
import Curvature.Optical.PhaseSlab.SliceTangent
import Curvature.Optical.Planar.Cap.Static

/-!
# Data for translated-patch alignment on a single slice

Definition `st:fd115-3:data` for `S = 0`. A smooth local extension of the product enters only
through its first jet at time zero. This jet consists of the slice metric, the lapse, the frame, the
phases, a symmetric second form `k` and the skew array `A_0`. The last two are free, because they
contain the time derivatives. No field equation is imposed. Time integrals are zero, time suprema
are values at zero, the energies are the cap terms, and the row of `P_χ,G_χ` is absent.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Rotation (arrayL2 arrayD)
open AngularCutoff.Rotation.FrameChart (metricD)
open AngularCutoff.Translated (graphCutoff ambientCutoff)
open Dispersive (angularD)
open Optical.AngularGeometry
open Optical.NormalData (Sign Ψ plus minus)
open Optical.NormalizedPhase (AngularBasis label)
open Optical.ScreenRules (frameArray)
open PhaseSlab (SliceTangent.form SliceTangent.Data)
open Strategy.Provisional (FaceLabels planeCoordinates)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ η : ℝ}

/-- The first jet at the slice zero of a smooth local extension of the product, with the spatial
frame and the phases `v_σ(0)`. -/
structure CapBackground (Λ : ℝ) where
  g : BilinearField 𝓘(ℝ,Space) Space
  k : BilinearField 𝓘(ℝ,Space) Space
  n : Space → ℝ
  E : Fin 3 → Space → Space
  A₀ : Fin 3 × Fin 3 → Space → ℝ
  v : Sign → Space × Sphere → ℝ
  one_ratio : 1 ≤ Λ
  phase : ∀ σ, SliceTangent.Data g k fun q => -v σ q
  compared : ∀ x w : Space, Λ⁻¹ * ‖w‖^2 ≤ SliceTangent.form g x w w ∧
    SliceTangent.form g x w w ≤ Λ * ‖w‖^2
  smooth_k : ContDiff ℝ ∞ (SliceTangent.form k)
  lapse : ∀ x, n x ∈ Icc (1/2:ℝ) 1
  smooth_n : ContDiff ℝ ∞ n
  smooth_E : ∀ i, ContDiff ℝ ∞ (E i)
  ortho : ∀ x i l, SliceTangent.form g x (E i x) (E l x) = if i = l then 1 else 0
  smooth_A₀ : ∀ I, ContDiff ℝ ∞ (A₀ I)
  skew : ∀ l i x, A₀ (l,i) x = -A₀ (i,l) x

namespace CapBackground

variable (B : CapBackground Λ)

theorem riemannian : IsRiemannian 𝓘(ℝ,Space) B.g := (B.phase plus).metric

/-- The slice measure. -/
def area : Measure Space := volume.withDensity fun x => ENNReal.ofReal
  (√(Matrix.of fun i j : Fin 3 =>
    SliceTangent.form B.g x (Sobolev.axis i) (Sobolev.axis j)).det)

/-- The norm in `L^q(Σ_0)` of the Euclidean length of an array of functions. -/
def norm {ι : Type*} [Fintype ι] (q : ℝ≥0∞) (U : ι → Space → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => √(∑ i, U i x ^ 2)) q B.area

/-- The derivatives along the frame, with the derivative index first. -/
def d {ι : Type*} (U : ι → Space → ℝ) (I : Fin 3 × ι) (x : Space) : ℝ :=
  fderiv ℝ (U I.2) x (B.E I.1 x)

/-- The arrays `(A_j)_{li} = g(∇_{E_j}E_i,E_l)` with the index `(j,l,i)`. -/
def spatialArray (I : Fin 3 × Fin 3 × Fin 3) (x : Space) : ℝ :=
  frameArray B.riemannian B.E I.1 x I.2.1 I.2.2

variable (σ : Sign) (θ : Sphere) (v : planeAt θ) (x : Space)

/-- The null lapse and the unit normal of the phase. -/
def b : ℝ := (B.phase σ).b x θ
def V : Space := (B.phase σ).N x θ

/-- The derivative `W = d_ωN[v]`. -/
def W : Space := (B.phase σ).W x θ v

/-- The screen derivative `C_v = Π(d_ωχ[v])Π` as a covariant tensor. -/
def shear : Space [×2]→L[ℝ] ℝ :=
  two ((SliceTangent.form B.g x).comp ((B.phase σ).U x θ v))

/-- The length of the spatial derivative `∇W` in the slice metric on both slots. -/
def lengthW : ℝ := √(∑ I : Fin 3 × Fin 3, SliceTangent.form B.g x
  ((B.phase σ).nabla (fun q => (B.phase σ).W q θ v) x (B.E I.1 x)) (B.E I.2 x) ^ 2)

/-- The derivative `d_ωb[v]`. -/
def lapseRate : ℝ := angularD (fun ν => B.b σ ν x) θ v

/-- The optical fields on the screen, `χ, ζ, κ, κ̄ = κ - d_P log n, k_P` and `d`. -/
def chi : Space [×2]→L[ℝ] ℝ := two ((B.phase σ).chi x θ)
def zeta : Space [×1]→L[ℝ] ℝ := one ((B.phase σ).zeta x θ)
def kappa : Space [×1]→L[ℝ] ℝ := one ((B.phase σ).kappa x θ)
def kappaBar : Space [×1]→L[ℝ] ℝ := one ((B.phase σ).kappa x θ -
  (fderiv ℝ (fun y => Real.log (B.n y)) x).comp ((B.phase σ).proj x θ))
def second : Space [×2]→L[ℝ] ℝ := two ((SliceTangent.form B.k x).bilinearComp
  ((B.phase σ).proj x θ) ((B.phase σ).proj x θ))
def defect : Space [×0]→L[ℝ] ℝ := ContinuousMultilinearMap.constOfIsEmpty ℝ _
  (SliceTangent.form B.k x (B.V σ θ x) (B.V σ θ x) -
    fderiv ℝ (fun y => Real.log (B.n y)) x (B.V σ θ x))

end CapBackground

/-- The norm in `H^{1/2}(P₀)` of a covariant field of the slice on the section of level c, read in
the coordinate vectors of the labels y. -/
def capHalf (L : Sharp.Frame.Leaf K) (X : FaceLabels ≃ₘ[ℝ] Space) (c : ℝ) {k : ℕ}
    (F : Space → Space [×k]→L[ℝ] ℝ) : ℝ≥0∞ :=
  Planar.fractional L (1/2) fun y => (Tensor.components Sharp.Frame.basis 0 k).symm fun ij =>
    F (X (c,y)) fun a => fderiv ℝ X (c,y) (0,Sharp.Frame.basis (ij.2 a))

/-- **Definition** `st:fd115-3:data` for `S = 0`. -/
structure CapData (K Λ η : ℝ) extends CapBackground Λ where
  one : 1 ≤ K
  range : η ∈ Icc (0:ℝ) 1
  spatial : toCapBackground.norm 2 toCapBackground.spatialArray +
    toCapBackground.norm 2 (toCapBackground.d toCapBackground.spatialArray) ≤
      ENNReal.ofReal (2*K*η)
  temporal : toCapBackground.norm 4 A₀ + toCapBackground.norm 2 (toCapBackground.d A₀) ≤
    ENNReal.ofReal (2*K*η)
  plane : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ
  round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ
  graph : Sign → Sphere → FaceLabels ≃ₘ[ℝ] Space
  optical : Sign → Sphere → FaceLabels ≃ₘ[ℝ] Space
  graph_symm : ∀ σ θ x, (graph σ θ).symm x = (v σ (x,θ),planeCoordinates (plane σ θ) x)
  optical_symm : ∀ σ θ x, (optical σ θ).symm x =
    (label (round σ θ)).symm (Ψ (fun q : ℝ × Space × Sphere => v σ q.2) 0 θ x)
  comparison : ∀ σ θ (q w : FaceLabels), (K^2)⁻¹ * (w.1^2 + ‖w.2‖^2) ≤
      SliceTangent.form g (optical σ θ q) (fderiv ℝ (optical σ θ) q w)
        (fderiv ℝ (optical σ θ) q w) ∧
    SliceTangent.form g (optical σ θ q) (fderiv ℝ (optical σ θ) q w)
      (fderiv ℝ (optical σ θ) q w) ≤ K^2 * (w.1^2 + ‖w.2‖^2)
  seed : Space × Sphere → ℝ
  smooth_seed : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ seed
  seed_minus : ∀ (x : Space) (θ : Sphere), minus.val * v minus (x,θ) = seed (x,θ)
  seed_plus : ∀ (x : Space) (θ : Sphere), plus.val * v plus (x,θ) = -seed (x,-θ)
  slope : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (y : R₂),
    ‖fderiv ℝ (fun y => ⟪θ.val,graph σ θ (c,y)⟫) y‖ ≤ K
  cap_metric : (⨆ x, ENNReal.ofReal (√(∑ I : Fin 3 × Fin 3, (SliceTangent.form g x
      (Sobolev.axis I.1) (Sobolev.axis I.2) - if I.1 = I.2 then 1 else 0) ^ 2))) +
    (arrayL2 (metricD (SliceTangent.form g)) + arrayL2 (arrayD (metricD (SliceTangent.form g)))) ≤
      ENNReal.ofReal (K*η)
  cap_limit : Tendsto (SliceTangent.form g) (cocompact Space)
    (𝓝 (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ))
  cap_normal : ∀ (σ : Sign) (θ : Sphere) (x : Space),
    |toCapBackground.b σ θ x - 1| + ‖toCapBackground.V σ θ x - σ.val • θ.val‖ ≤ K*η
  cap_hessian : ∀ (σ : Sign) (θ : Sphere) (x : Space),
    ‖PhaseSlab.roundH (fun ν => toCapBackground.V σ ν x) θ‖ ≤ K
  leaf : Sign → Sphere → ℝ → Sharp.Frame.Leaf K
  leaf_bounds : ∀ σ θ c, Planar.Cap.Bounds (leaf σ θ c)
  leaf_metric : ∀ σ θ c (y w z : R₂), (leaf σ θ c).P.g y w z =
    SliceTangent.form g (graph σ θ (c,y)) (fderiv ℝ (graph σ θ) (c,y) (0,w))
      (fderiv ℝ (graph σ θ) (c,y) (0,z))
  ordinary : ∀ σ θ c,
    capHalf (leaf σ θ c) (graph σ θ) c (toCapBackground.chi σ θ) +
      capHalf (leaf σ θ c) (graph σ θ) c (toCapBackground.zeta σ θ) +
      capHalf (leaf σ θ c) (graph σ θ) c (toCapBackground.kappa σ θ) +
      capHalf (leaf σ θ c) (graph σ θ) c (toCapBackground.kappaBar σ θ) +
      capHalf (leaf σ θ c) (graph σ θ) c (toCapBackground.second σ θ) +
      capHalf (leaf σ θ c) (graph σ θ) c (toCapBackground.defect σ θ) ≤ ENNReal.ofReal (K*η)
  bounded : ∀ σ θ (w : planeAt θ), ‖w‖ = 1 → ∀ x,
    √(SliceTangent.form g x (toCapBackground.W σ θ w x) (toCapBackground.W σ θ w x)) ≤ K
  angular : ∀ σ θ c (w : planeAt θ), ‖w‖ = 1 →
    eLpNorm (fun y : R₂ => toCapBackground.lengthW σ θ w (graph σ θ (c,y))) 2 volume +
      capHalf (leaf σ θ c) (graph σ θ) c (toCapBackground.shear σ θ w) +
        (⨆ y : R₂, ENNReal.ofReal |toCapBackground.lapseRate σ θ w (graph σ θ (c,y))|) ≤
          ENNReal.ofReal (K*η)

namespace CapData

variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The height of the initial graph over `ω^⊥`. -/
def height (y : R₂) : ℝ := ⟪θ.val,D.graph σ θ (c,y)⟫

/-- The four translated graph cutoffs with center `x₀`. -/
def cutoff (x₀ : Space) (m : ℕ) : R₂ → ℝ :=
  graphCutoff (D.plane σ θ).repr.symm (D.height σ θ c) x₀ K Λ m

/-- The ambient cutoff with center `x₀`. -/
def ambient (_ : CapData K Λ η) (x₀ : Space) : Space → ℝ := ambientCutoff x₀ K Λ

end CapData
end Curvature.Optical.Alignment
