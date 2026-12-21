import Curvature.Registration.SmallGraph.Cylinders

/-!
# Identity reference chart on the open model cylinder

For `st:fe001-1:graphs` take the actual open submanifold of Euclidean
four-space. A point of the cylinder supplies the default value of the
inverse outside the chart. The coefficients and their derivatives on
the cylinder are independent of this choice.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Scalar (Target)
open Sobolev (axis)
open Atlas (differential coefficients)

local notation "D₄" => 𝓘(ℝ,Target)

def openCylinder (a : ℝ) : Opens Target := ⟨cylinder a 6,cylinder_open a 6⟩

variable {a : ℝ}

def origin (ha : 0 < a) : openCylinder a :=
  ⟨Einstein.point 0 0,by simpa using ha,by simp⟩

namespace IdentityChart

variable {U : Opens Target} (p : U) {q : U} {g : BilinearField D₄ U}

theorem source : (chartAt Target p).source = univ := by
  rw [Opens.chartAt_eq]
  simp [mfld_simps]

theorem target : (chartAt Target p).target = (U : Set Target) := by
  rw [Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_def]
  simp [mfld_simps]

theorem derivative (hq : q ∈ (chartAt Target p).source) (v : TangentSpace D₄ q) :
    differential (chart_mem_maximalAtlas (I := D₄) (n := ∞) p) hq v = v := by
  rw [Atlas.differential_apply]
  change mfderiv D₄ D₄ (extChartAt D₄ q) q v = v
  rw [mfderiv_extChartAt_self]
  rfl

theorem inverse (hq : q ∈ (chartAt Target p).source) (v : Target) :
    (differential (chart_mem_maximalAtlas (I := D₄) (n := ∞) p) hq).symm v = v :=
  (derivative p hq _).symm.trans (ContinuousLinearEquiv.apply_symm_apply _ _)

theorem coefficients_eq (g : BilinearField D₄ U) (q : U) :
    coefficients (chartAt Target p) g q.val = g q := by
  have hq : q ∈ (chartAt Target p).source := by rw [source]; exact mem_univ _
  ext v w
  change coefficients (chartAt Target p) g (chartAt Target p q) v w = _
  rw [Atlas.coefficients_apply (chart_mem_maximalAtlas p) hq,inverse,inverse]
  rfl

variable (hg : IsLorentzian D₄ g) (ho : DivCurl.TimeOrientation D₄ g)
    (ht : ∀ q : U, ho.future q (axis 0))
    (hs : ∀ q : U, ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < g q w w)
    (hz : hg.toSmoothMetric.Vacuum)

include hg ho ht hs hz in
def model : Reference U where
  g := g
  metric := hg
  o := ho
  y := chartAt Target p
  chart := chart_mem_maximalAtlas p
  future q hq := by rw [inverse]; exact ht q
  space := by
    intro x hx
    rw [target] at hx
    rw [coefficients_eq p g ⟨x,hx⟩]
    exact hs ⟨x,hx⟩
  vacuum := by
    intro x hx _
    obtain ⟨q,hq,rfl⟩ := (chartAt Target p).surjOn hx
    have hc := chart_mem_maximalAtlas (I := D₄) (n := ∞) p
    ext v w
    obtain ⟨v,rfl⟩ := (differential hc hq).surjective v
    obtain ⟨w,rfl⟩ := (differential hc hq).surjective w
    rw [← Bochner.ricci_inChart hg.toSmoothMetric hc hq,SmoothMetric.ricciValue,hz]
    rfl

include hg ho ht hs hz

theorem metric_eq {G : Target → Chart.Form Target} (hG : ∀ q : U, g q = G q.val) :
    EqOn (model p hg ho ht hs hz).G G U := fun x hx =>
  (coefficients_eq p g ⟨x,hx⟩).trans (hG ⟨x,hx⟩)

theorem jet_eq {G : Target → Chart.Form Target} (hG : ∀ q : U, g q = G q.val)
    {x : Target} (hx : x ∈ U) :
    fderiv ℝ (model p hg ho ht hs hz).G x = fderiv ℝ G x :=
  ((metric_eq p hg ho ht hs hz hG).eventuallyEq_of_mem (U.isOpen.mem_nhds hx)).fderiv_eq

end IdentityChart
end Curvature.Registration.SmallGraph
