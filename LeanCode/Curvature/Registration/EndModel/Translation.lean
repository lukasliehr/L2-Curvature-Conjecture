import Curvature.Registration.EndModel.Norm
import Curvature.Registration.EndModel.Frame
import Curvature.Geometry.LapseEquation.Slice
import Curvature.Einstein.EndWaves.Constraints
import Curvature.Harmonic.Exterior.Data

/-!
# Translating the wave to an exterior centre

In step 4 of `st:fd217-1:registration`, keep the Cartesian time axis
and translate the spatial variables. The six-ball lies strictly inside
the vacuum annulus. Translation preserves the differential of the
coefficient field and the pointwise Ricci identity.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Registration.EndModel

open Scalar (Target)
open Harmonic (X)
open Sobolev (axis)
open SmallGraph (cylinder entryLength)
open Einstein (point spacePart Sym Mat metric jet)
open Einstein.EndWaves (Wave annulus)
open Einstein.CanonicalData (g₀ g₁)
open Weighted.TensorChange (Comparable)

structure Cylinder (a B : ℝ) (G : Target → Chart.Form Target) : Prop where
  height : 0 < a
  model : WaveHit.Model G a
  regular : Chart.IsMetricOn G (cylinder a 6)
  space : ∀ y ∈ cylinder a 6, ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < G y w w
  vacuum : ∀ y ∈ cylinder a 6, Chart.ricci G y = 0
  inverse : ∀ y ∈ cylinder a 6, ‖(G y).inverse‖ ≤ 8
  derivative : ∀ y ∈ cylinder a 6, entryLength (fderiv ℝ G y) ≤ B
  lower : ∀ y ∈ cylinder a 6, y 0 = 0 → ∀ w : Target, w 0 = 0 → ‖w‖ ^ 2 / 4 ≤ G y w w

/-- The spatial velocity is twice the original second form for these
data. The model's own second form has the opposite sign. -/
structure Base (G : Target → Chart.Form Target) (h l : X → Chart.Form X) : Prop where
  first : ∀ x : X, ‖x‖ < 6 → ∀ u v : X, G (point 0 x) (point 0 u) (point 0 v) = h x u v
  velocity : ∀ x : X, ‖x‖ < 6 → ∀ u v : X,
    fderiv ℝ G (point 0 x) (axis 0) (point 0 u) (point 0 v) = 2 * l x u v

def translate (q : X) (g : Target → Sym 4) (y : Target) := metric g (y + point 0 q)

theorem translated_point (t : ℝ) (x q : X) :
    point t x + point 0 q = point t (x+q) := by
  ext i
  cases i using Fin.cases <;> simp

theorem translated_shift (y : Target) (q : X) :
    y + point 0 q = point (y 0) (spacePart y + q) := by
  rw [← translated_point,Einstein.point_spacePart]

theorem spatial_form (A : Mat 4) (v w : X) :
    RicciCoordinates.form A (point 0 v) (point 0 w) =
      v.ofLp ⬝ᵥ Einstein.spatial A *ᵥ w.ofLp := by
  rw [form_dot,dotProduct,Fin.sum_univ_succ]
  simp only [Einstein.point_time,zero_mul,zero_add,Einstein.point_space]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [mulVec,mulVec,dotProduct,dotProduct,Fin.sum_univ_succ]
  simp [Einstein.spatial]

theorem temporal_form (A : Mat 3) (v : Target) :
    RicciCoordinates.form (Einstein.block (-1) 0 0 A) (axis 0) v = -v 0 := by
  rw [form_dot]
  change Pi.single (0:Fin 4) (1:ℝ) ⬝ᵥ _ = _
  rw [single_dotProduct,one_mul,mulVec,dotProduct,Fin.sum_univ_succ]
  simp

theorem norm_spatial (v : X) : ‖point 0 v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp

theorem spatial_positive {A : Mat 4} (ha : (Einstein.spatial A).PosDef) (w : Target)
    (hw : w 0 = 0) (hn : w ≠ 0) : 0 < RicciCoordinates.form A w w := by
  have he : point 0 (spacePart w) = w := by rw [← hw,Einstein.point_spacePart]
  have h : (spacePart w).ofLp ≠ 0 := by
    intro hz
    have hu : spacePart w = 0 := PiLp.ext fun i => congrFun hz i
    apply hn
    rw [← he,hu]
    ext i
    cases i using Fin.cases <;> simp
  rw [← he,spatial_form]
  simpa only [star_trivial] using ha.dotProduct_mulVec_pos h

variable {m : ℕ} {a B r R d s : ℝ} {D : MaximalData} {q : X}
    {c : Harmonic.ExteriorChart D.metric s (25/8)}
    {g : Target → Sym 4}

theorem shifted_annulus (h₁ : r+8 < ‖q‖) (h₂ : ‖q‖+8 < R)
    {x : X} (hx : ‖x‖ < 6) : x+q ∈ annulus (r+1) (R-1) := by
  have hl := norm_sub_le (x+q) x
  rw [add_sub_cancel_left] at hl
  constructor <;> linarith [norm_add_le x q]

theorem shifted_slab (ha : 0 < a) {y : Target} (hy : y ∈ cylinder a 6) (q : X) :
    y + point 0 q ∈ Einstein.Iteration.openSlab (2*a) := by
  rw [translated_shift]
  have ht := abs_lt.mp hy.1
  exact Einstein.Iteration.point_mem_openSlab (by constructor <;> linarith [ht.1,ht.2]) _

variable (ha : 0 < a) (hr : s+2 < r) (h₁ : r+8 < ‖q‖) (h₂ : ‖q‖+8 < R)
    (hg : Wave m r R a d B c.G (c.J D.k) g)
    (hc : ∀ x ∈ Weighted.exterior s, Comparable (c.G x) 4⁻¹ 4)

include hr h₁ h₂ hg

theorem initial {x : X} (hx : ‖x‖ < 6) :
    (g (point 0 x + point 0 q)).val = Einstein.block (-1) 0 0 (c.G (x+q)) ∧
    Einstein.spatial (jet g (point 0 x + point 0 q) 0).val = (2:ℝ) • c.J D.k (x+q) := by
  have he := shifted_annulus h₁ h₂ hx
  have hx' : x+q ∈ annulus r R := ⟨by linarith [he.1],by linarith [he.2]⟩
  have ht : x+q ∈ c.y.target := c.mem_target.mpr (by linarith [hx'.1])
  have h := Einstein.EndWaves.Constraints.patch D c c.y.open_target (Subset.refl _)
    (eqOn_refl _ _) (eqOn_refl _ _)
  have P : Einstein.CanonicalData.Patch c.y.target c.G (-c.J D.k) :=
    ⟨h.openSet,fun i j => (h.metric i j).of_le (by simp),
      fun i j => (h.second i j).continuousOn,h.positive,h.symmetric⟩
  rw [translated_point,(hg.initial _ hx').1,(hg.initial _ hx').2,P.g₀_val ht,P.g₁_val ht]
  refine ⟨rfl,?_⟩
  ext i j
  simp [Einstein.spatial]

include ha

theorem base :
    Base (translate q g) (fun x => Atlas.coefficients c.y D.g (x+q))
      (fun x => Atlas.coefficients c.y D.k (x+q)) := by
  constructor
  · intro x hx u v
    change RicciCoordinates.form (g _).val _ _ = _
    rw [(initial hr h₁ h₂ hg hx).1,spatial_form,← Harmonic.field_metricMatrix]
    change u.ofLp ⬝ᵥ (c.G (x+q)) *ᵥ v.ofLp = RicciCoordinates.form _ _ _
    rw [RicciCoordinates.form_apply,dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      change u i * (c.G (x+q) i j * v j) = c.G (x+q) i j * (u i * v j)
      ring
  · intro x hx u v
    have hy : point 0 x ∈ cylinder a 6 := ⟨by simpa using ha,by simpa using hx⟩
    have hd := (hg.smooth.contDiffAt ((Einstein.Iteration.isOpen_openSlab _).mem_nhds
      (shifted_slab ha hy q))).differentiableAt (by simp)
    unfold translate
    rw [fderiv_comp_add_right,derivative_form hd]
    change RicciCoordinates.form (jet g _ 0).val _ _ = _
    rw [spatial_form,(initial hr h₁ h₂ hg hx).2,smul_mulVec,dotProduct_smul,
      smul_eq_mul,← Harmonic.field_metricMatrix]
    congr 1
    rw [RicciCoordinates.field,RicciCoordinates.form_apply,dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      change u i * (c.J D.k (x+q) i j * v j) = c.J D.k (x+q) i j * (u i * v j)
      ring

end Curvature.Registration.EndModel
