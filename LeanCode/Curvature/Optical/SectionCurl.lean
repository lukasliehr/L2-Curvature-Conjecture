import Curvature.Optical.SectionCurl.Algebra
import Curvature.Sharp.Frame.Time.Basic
import Curvature.Sharp.Frame.Spatial.Identity

/-!
# Section curl on a time-dependent plane

Definition `st:alignment:curl-defs`. A smooth metric time connection
is specified by its matrix on coordinate vectors. There is no bound
on the spatial metric and no parallel frame is required. The section
derivative is the Levi-Civita derivative of each fixed-time metric.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.SectionCurl

open Sharp (X)
open Sharp.Frame (basis SlabField)

variable {r q : ℕ}

/-- The mixed tensor rule, with the time derivative taken on the given
interval even at an included endpoint. -/
def Dt (I : Set ℝ) (A : ℝ × X → X →L[ℝ] X) (F : SlabField r q) : SlabField r q :=
  fun z => (Tensor.components basis r q).symm fun ij =>
    Tensor.covar (Tensor.frameMatrix basis (A z)) (Sharp.Frame.Spatial.array basis (F z))
      (Matrix.of fun i j => derivWithin
        (fun t => Tensor.components basis r q (F (t,z.2)) (i,j)) I z.1) ij.1 ij.2

theorem Dt_scalar (I : Set ℝ) (A : ℝ × X → X →L[ℝ] X) (F : SlabField 0 0) (z : ℝ × X) :
    Tensor.scalarEquiv X (Dt I A F z) =
      derivWithin (fun t => Tensor.scalarEquiv X (F (t,z.2))) I z.1 := by
  rw [← Tensor.scalar_component basis _ Fin.elim0 Fin.elim0,Dt,
    LinearEquiv.apply_symm_apply,Tensor.covar_apply]
  simp [Tensor.scalar_component]

local notation "P" => 𝓘(ℝ,X)

variable {g : BilinearField 𝓘(ℝ,X) X}

def spatial (hg : IsRiemannian P g) (A : X → Tensor X 0 q) (x v : X) : Tensor X 0 q :=
  Tensor.covAt basis hg.toSmoothMetric (fun y => A y) x v

def spatialGradient (hg : IsRiemannian P g) (A : X → Tensor X 0 q) (x : X) : Tensor X 0 (q+1) :=
  Tensor.covariantDerivative basis hg.toSmoothMetric (fun y => A y) x

theorem spatial_insert (hg : IsRiemannian P g) (A : X → Tensor X 0 q) (x v : X) :
    Tensor.insert 0 v (spatialGradient hg A x) = spatial hg A x v :=
  Tensor.covariantDerivative_insert basis hg.toSmoothMetric (fun y => A y) x v

def curl (hg : IsRiemannian P g) (A : X → Tensor X 0 2) (x : X) : Tensor X 0 3 :=
  curlSlots (spatialGradient hg A x)

theorem curl_apply (hg : IsRiemannian P g) (A : X → Tensor X 0 2) (x a b c : X) :
    value (curl hg A x) ![a,b,c] =
      bilinear (spatial hg A x b) a c - bilinear (spatial hg A x c) a b := by
  rw [curl,curlSlots_apply,bilinear_apply,bilinear_apply,← spatial_insert,← spatial_insert,
    value_insert,value_insert]
  congr 2

/-- Smooth section data with an arbitrary metric time connection. -/
structure Data (s : ℝ) where
  time : s ∈ Ioc 0 1
  γ : ℝ → X → Chart.Form X
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × X => γ z.1 z.2) (Icc 0 s ×ˢ univ)
  metric : ∀ t ∈ Icc 0 s, IsRiemannian P (fun x => γ t x)
  A : ℝ × X → X →L[ℝ] X
  connection : ContDiffOn ℝ ∞ A (Icc 0 s ×ˢ univ)
  compatible : ∀ t ∈ Icc 0 s, ∀ x v w : X,
    HasDerivWithinAt (fun r => γ r x v w)
      (γ t x (A (t,x) v) w + γ t x v (A (t,x) w)) (Icc 0 s) t
  n : ℝ × X → ℝ
  lapse : ContDiffOn ℝ ∞ n (Icc 0 s ×ˢ univ)
  positive : ∀ z ∈ Icc 0 s ×ˢ (univ : Set X), 0 < n z
  χ : SlabField 0 2
  smooth_χ : Sharp.Frame.Smooth s χ
  symmetric : ∀ z ∈ Icc 0 s ×ˢ (univ : Set X), ∀ v w, bilinear (χ z) v w = bilinear (χ z) w v

namespace Data
variable {s : ℝ} (d : Data s)

def timeDerivative := @Dt r q (Icc 0 s) d.A

def twisting (w : SlabField 0 1) : SlabField 0 3 := fun z => T (d.γ z.1 z.2).toBilinForm (w z)

def sectionCurl (A : SlabField 0 2) {t : ℝ} (ht : t ∈ Icc 0 s) :=
  curl (d.metric t ht) (fun x => A (t,x))

def expansion {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :=
  tau ((d.metric t ht).flat x) (d.χ (t,x))

def scaled : SlabField 0 2 := fun z => K (d.n z) (d.χ z)

def action (w : SlabField 0 1) {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :=
  dot (V := X) ((d.metric t ht).flat x) (d.χ (t,x)) (w (t,x))

end Data
end Curvature.Optical.SectionCurl
