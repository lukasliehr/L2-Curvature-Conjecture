import Curvature.Optical.Surface

/-!
# Connection form of an orthonormal frame on the plane

Part 11, `st:hodge:abelian`. In the standard chart the frame matrix
has one column per frame vector. Its sign is retained even when the
frame reverses the standard orientation.
-/

open Module Set IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Abelian

open Atlas

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "I" => 𝓘(ℝ,P)
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "χ" => OpenPartialHomeomorph.refl P

variable {g : BilinearField I P} (f : Surface.Frame g univ)

def frameMatrix (p : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (fun v : P => v i) (f.e j p)

def metricMatrix (g : BilinearField I P) (p : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => g p (b i) (b j)

def component (i : Fin 2) : P → ℝ := f.Γ (fun _ => b i)

private theorem standard_chart : χ ∈ maximalAtlas I ∞ P := chart_mem_maximalAtlas 0

private theorem vector_standard (X : TangentField P P) (p : P) :
    vectorCoords χ X p = (X p : P) := by
  change vectorCoords χ X (χ p) = _
  rw [vectorCoords_apply standard_chart (mem_univ p)]
  change mfderiv I I (id : P → P) p (X p) = _
  rw [mfderiv_id]
  rfl

private theorem constant_standard (v : P) : constantField χ v = fun _ => v := by
  funext p
  exact (vector_standard (constantField χ v) p).symm.trans
    (constantField_coords standard_chart v (mem_univ p))

theorem coordinates (p : P) :
    fderiv ℝ (component f 1) p (b 0) - fderiv ℝ (component f 0) p (b 1) =
      -Real.sign (frameMatrix f p).det * f.K p * Real.sqrt (metricMatrix g p).det := by
  have he : f.components χ b p = frameMatrix f p := by
    ext i j
    rw [Surface.Frame.components,Basis.toMatrix_apply,vector_standard]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
      frameMatrix,Matrix.of_apply]
  have hg : Chart.gram (coefficients χ g p) b = metricMatrix g p := by
    ext i j
    rw [Chart.gram_apply]
    change g p (mfderiv I I (id : P → P) p (b i)) (mfderiv I I (id : P → P) p (b j)) = _
    rw [mfderiv_id]
    rfl
  have hc (i) : f.ΓIn χ (b i) = component f i := by
    rw [Surface.Frame.ΓIn,constant_standard]
    rfl
  have h := f.coordinates standard_chart (p := p) (mem_univ p) (mem_univ p) b
  rw [OpenPartialHomeomorph.refl_apply,id_eq,hc,hc,he,hg] at h
  rw [h,mul_right_comm]

/-- The area form, frame derivatives, curvature form on local fields,
and signed coordinate equation for the global frame. -/
theorem abelian (p : P) :
    f.area p (f.e 0 p) (f.e 1 p) = 1 ∧
    (∀ X : TangentField P P,
      f.metric.cov X (f.e 0) p = f.Γ X p • f.e 1 p ∧
      f.metric.cov X (f.e 1) p = (-f.Γ X p) • f.e 0 p) ∧
    (∀ {W : Set P} {X Y : TangentField P P}, IsOpen W → p ∈ W →
      SmoothOn X W → SmoothOn Y W → f.dΓ X Y p = -f.K p * f.area p (X p) (Y p)) ∧
    fderiv ℝ (component f 1) p (b 0) - fderiv ℝ (component f 0) p (b 1) =
      -Real.sign (frameMatrix f p).det * f.K p * Real.sqrt (metricMatrix g p).det :=
  ⟨f.area_frame (mem_univ p),
    fun X => ⟨f.cov_first (mem_univ p) X, f.cov_second (mem_univ p) X⟩,
    fun hw hp hx hy => f.curvature hw (subset_univ _) hp hx hy, coordinates f p⟩

end Curvature.Optical.Abelian
