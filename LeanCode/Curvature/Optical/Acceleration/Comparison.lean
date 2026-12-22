import Curvature.Optical.Acceleration.Chart
import Curvature.Optical.Acceleration.Continuity

/-!
# Comparing product coordinates and spacetime derivatives

The open product chart has the identity as time coordinate. Transfer
the full covariant derivatives to that chart before inserting the
projected test vectors. The derivative direction can be arbitrary.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "D" => ℝ × E
local notation "W" => cylinder a c E

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Tensor (oneFormEquiv Field)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem cylinder_nhds (χ : OpenPartialHomeomorph M E) (q : times a c × M) :
    W ∈ 𝓝 (coords χ (includeInterior q)) :=
  prod_mem_nhds (Icc_mem_nhds q.1.property.1 q.1.property.2) univ_mem

theorem christoffel_box (hχ : χ ∈ maximalAtlas S ∞ M) (hx : q.2 ∈ χ.source) :
    d.Γ χ (coords χ (includeInterior q)) =
      Chart.christoffel (coefficients (box q.1 χ) d.ambient.metric) (box q.1 χ q) :=
  d.Γ_eq (isOpen_Ioo.prod χ.open_target)
    ⟨mem (Ioo_subset_Icc_self q.1.property),q.1.property,χ.map_source hx⟩
    (d.ambient.block q.1 hχ).ambient.smooth
    (fun _ hw => (d.metricIn_box q.1 hχ hw.2).symm)

theorem curvature_box (hχ : χ ∈ maximalAtlas S ∞ M) (hx : q.2 ∈ χ.source)
    (u v w y : TangentSpace A q) :
    let z := coords χ (includeInterior q)
    d.metricIn χ z (d.curvatureOpIn χ z (linear hχ hx u) (linear hχ hx v) (linear hχ hx y))
      (linear hχ hx w) = d.ambient.smooth.four q u v w y := by
  have hb : q ∈ (box q.1 χ).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩
  have he := d.curvatureIn_eq
    (show coords χ (includeInterior q) ∈ W ∩ (Ioo a c ×ˢ χ.target) from
      ⟨mem (Ioo_subset_Icc_self q.1.property),q.1.property,χ.map_source hx⟩)
    (d.ambient.block q.1 hχ).ambient (fun _ hw => (d.metricIn_box q.1 hχ hw.2).symm)
  rw [d.ambient.smooth.four_inChart (box_atlas q.1 hχ) hb]
  simp only [box_deriv q.1 hχ hb]
  exact DFunLike.congr_fun he ![linear hχ hx u,linear hχ hx v,linear hχ hx w,linear hχ hx y]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ (ℝ × E)}

theorem oneDerivative_open (hχ : χ ∈ maximalAtlas S ∞ M) (hq : includeInterior q ∈ d.Ω)
    (hx : q.2 ∈ χ.source)
    {F : Field (ℝ × E) (times a c × M) 0 1} (hF : d.interior.screen.IsForm b F)
    {G : D → Lin D ℝ} (hG : ExtendsAt ∞ W (coords χ (includeInterior q)) G)
    (he : ∀ r : times a c × M, includeInterior r ∈ d.Ω → ∀ hr : r.2 ∈ χ.source,
      ∀ v, oneFormEquiv _ (F r) v = G (coords χ (includeInterior r)) (linear hχ hr v))
    (X : TangentField (ℝ × E) (times a c × M)) (y : (d.interior.screen.fibre q).plane) :
    oneFormEquiv _ (d.interior.screen.derivative b X F q) y.val =
      d.gradOneIn χ G (coords χ (includeInterior q)) (linear hχ hx (X q)) (linear hχ hx y.val) := by
  have hb : q ∈ (box q.1 χ).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩
  have hn := cylinder_nhds χ q
  have hd : DifferentiableAt ℝ G (box q.1 χ q) :=
    ((hG.regular (mem_of_mem_nhds hn)).contDiffAt hn).differentiableAt (by simp)
  have hc := Acceleration.one_chart (box_atlas q.1 hχ) hb hq hF hd
    (fun r hr hr' v => by rw [box_deriv q.1 hχ hr']; exact he r hr hr'.2 v) X y
  rw [gradOneIn,d.christoffel_box hχ hx,fderivWithin_of_mem_nhds hn]
  simp only [box_deriv q.1 hχ hb] at hc
  exact hc

theorem twoDerivative_open (hχ : χ ∈ maximalAtlas S ∞ M) (hq : includeInterior q ∈ d.Ω)
    (hx : q.2 ∈ χ.source)
    {F : Field (ℝ × E) (times a c × M) 0 2} (hF : d.interior.screen.IsForm b F)
    {G : D → Form D} (hG : ExtendsAt ∞ W (coords χ (includeInterior q)) G)
    (he : ∀ r : times a c × M, includeInterior r ∈ d.Ω → ∀ hr : r.2 ∈ χ.source,
      ∀ u v, value (F r) ![u,v] = G (coords χ (includeInterior r)) (linear hχ hr u) (linear hχ hr v))
    (X : TangentField (ℝ × E) (times a c × M)) (y z : (d.interior.screen.fibre q).plane) :
    letI := tangent_finite A q
    bilinear (d.interior.screen.derivative b X F q) y.val z.val =
      d.gradTwoIn χ G (coords χ (includeInterior q)) (linear hχ hx (X q))
        (linear hχ hx y.val) (linear hχ hx z.val) := by
  letI := tangent_finite A q
  have hb : q ∈ (box q.1 χ).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩
  have hn := cylinder_nhds χ q
  have hd : DifferentiableAt ℝ G (box q.1 χ q) :=
    ((hG.regular (mem_of_mem_nhds hn)).contDiffAt hn).differentiableAt (by simp)
  have hc := Acceleration.two_chart (box_atlas q.1 hχ) hb hq hF hd
    (fun r hr hr' u v => by
      rw [box_deriv q.1 hχ hr',box_deriv q.1 hχ hr']
      exact he r hr hr'.2 u v) X y z
  rw [gradTwoIn,d.christoffel_box hχ hx,fderivWithin_of_mem_nhds hn]
  simp only [box_deriv q.1 hχ hb] at hc
  exact hc

end Curvature.Optical.ClosedData
