import Curvature.Initial.Double
import Curvature.Measure.ChartDensity

/-!
# Graph coordinates for the finite-regularity area measure

In `st:initial-dd:caps` (G1), regularity of the phase and the metric
does not impose a smooth atlas of all orders. Use all C¹ local
parametrizations of the actual level with linear inverse projection.
The inverse function charts for the double foliation supply a cover.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.DiagonalCaps
open Parabolic.Graph (Ambient Plane)
open Double (Phase)
open Sobolev (axis)

variable {M : Double.Metric} {p : Phase M} {s : ℝ}

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

structure Patch (p : Phase M) (s : ℝ) where
  domain : Set Plane
  image : Set (p.level s)
  chart : Plane → p.level s
  coord : Ambient →L[ℝ] Plane
  domain_open : IsOpen domain
  image_open : IsOpen image
  smooth : ContDiffOn ℝ 1 (fun y => (chart y).val) domain
  maps : MapsTo chart domain image
  maps_back : ∀ x ∈ image, coord x.val ∈ domain
  left : ∀ y ∈ domain, coord (chart y).val = y
  right : ∀ x ∈ image, chart (coord x.val) = x

namespace Patch

def drop (j : Fin 3) : Ambient →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun i => x (j.succAbove i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def insert (j : Fin 3) (s : ℝ) (y : Plane) : Ambient :=
  WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) s y.ofLp)

theorem insert_same (j : Fin 3) (s : ℝ) (y : Plane) : insert j s y j = s :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) j s y.ofLp

theorem insert_other (j : Fin 3) (s : ℝ) (y : Plane) (i : Fin 2) :
    insert j s y (j.succAbove i) = y i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j s y.ofLp i

theorem insert_regular (j : Fin 3) (s : ℝ) : ContDiff ℝ 1 (insert j s) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp only [insert_same]; exact contDiff_const
  · simp only [insert_other]; exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

theorem exists_at (x : p.level s) : ∃ A : Patch p s, x ∈ A.image := by
  classical
  obtain ⟨j,e,h⟩ := p.chart_at x.property.1
  let U := insert j s ⁻¹' e.target
  let V := (Subtype.val : p.level s → Ambient) ⁻¹' e.source
  let g := e.symm ∘ insert j s
  have he (z : Ambient) (hz : z ∈ e.source) : drop j (e z) = drop j z := by
    ext1 i
    change e z (j.succAbove i) = z (j.succAbove i)
    rw [h.same,p.coordinates_apply j (h.inside hz).1,if_neg (j.succAbove_ne i)]
  have hx (y : Plane) (hy : y ∈ U) : g y ∈ e.source := e.map_target hy
  have hz (y : Plane) (hy : y ∈ U) : g y ∈ p.level s := by
    rw [h.level_coordinate (hx y hy),show g = e.symm ∘ insert j s from rfl,Function.comp_apply,e.right_inv hy,insert_same]
  let f (y : Plane) : p.level s := if hy : y ∈ U then ⟨g y,hz y hy⟩ else x
  have hf (y : Plane) (hy : y ∈ U) : (f y).val = g y := by simp [f,hy]
  have hi (z : p.level s) (hm : z ∈ V) : insert j s (drop j z.val) = e z.val := by
    apply PiLp.ext
    intro i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i
    · exact (insert_same ..).trans ((h.level_coordinate hm).mp z.property).symm
    rw [insert_other,← he _ hm]
    rfl
  have hu (z : p.level s) (hm : z ∈ V) : drop j z.val ∈ U := by
    change insert j s (drop j z.val) ∈ e.target
    rw [hi z hm]
    exact e.map_source hm
  have hg : ContDiffOn ℝ 1 g U :=
    (h.backward.of_le (by norm_num : (1:ℕ∞ω) ≤ 3)).comp
      (insert_regular j s).contDiffOn (fun _ hy => hy)
  refine ⟨⟨U,V,f,drop j,e.open_target.preimage (insert_regular j s).continuous,
    e.open_source.preimage continuous_subtype_val,hg.congr hf,?_,hu,?_,?_⟩,h.mem⟩
  · intro y hy
    change (f y).val ∈ e.source
    rw [hf y hy]
    exact hx y hy
  · intro y hy
    rw [hf y hy,← he _ (hx y hy),show g = e.symm ∘ insert j s from rfl,Function.comp_apply,e.right_inv hy]
    exact PiLp.ext (insert_other j s y)
  · intro z hm
    apply Subtype.ext
    rw [hf _ (hu z hm),show g = e.symm ∘ insert j s from rfl,Function.comp_apply,hi z hm,e.left_inv hm]

end Patch
end Curvature.Initial.DiagonalCaps
