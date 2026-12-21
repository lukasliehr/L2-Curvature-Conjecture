import Curvature.Registration.HitHeight.Basic
import Curvature.Registration.CoreRegion.Speed
import Curvature.Geometry.NormalLapse.Slab
import Curvature.Geometry.Time.Coordinate

/-!
# Smooth clock coordinates at a hit

For `st:P0-match:causal:local`, work at a positive time strictly
inside the available segment interval. A product representative
and the chart of the label space make the witness clock an ordinary
smooth function with strictly positive time derivative.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E E' H H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I' M'}
    {t : M → ℝ} {t' : M' → ℝ} {ι : D.M → M} {ι' : D.M → M'}
    {F : ℝ × D.M → M} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I' J' g' t' ι' F')
    {e e' : OpenPartialHomeomorph M M'} {a b s r r' : ℝ} {x : D.M}

local notation "A" => 𝓘(ℝ,ℝ × X)
variable {χ : OpenPartialHomeomorph D.M X}

theorem product_smoothAt (hd : d.Smooth) (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hχ : χ ∈ maximalAtlas S ∞ D.M) (hx : x ∈ χ.source) (hr : r ∈ Ioo 0 b) :
    ContMDiffAt A I ∞ (fun z : ℝ × X => F (z.1,χ.symm z.2)) (r,χ x) := by
  let z := (r,χ x)
  let Y := Temporal.inLabels F χ
  have he : Y z = F (r,x) := congrArg (fun y => F (r,y)) (χ.left_inv hx)
  have ht := hJ (Ioo_subset_Icc_self hr)
  have hn : J.carrier ×ˢ χ.target ∈ 𝓝 z :=
    prod_mem_nhds (mem_of_superset (Icc_mem_nhds hr.1 hr.2) hJ)
      (χ.open_target.mem_nhds (χ.map_source hx))
  obtain ⟨R,hR⟩ := (d.smooth_product hd).2.1.chart χ hχ r ht x hx (Y z)
    (by rw [← he]; exact mem_extChartAt_source _)
  change ContMDiffAt A I ∞ Y z
  apply (contMDiffAt_iff_of_mem_source (mem_chart_source (ℝ × X) z) (mem_chart_source H (Y z))).mpr
  refine ⟨(d.product.inLabels_continuous χ).continuousAt hn,ContDiffAt.contDiffWithinAt ?_⟩
  apply (R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).congr_of_eventuallyEq
  filter_upwards [hn,R.isOpen.mem_nhds hR] with u hu hm
  have h := R.agrees u.1 hu.1 (χ.symm u.2) (χ.map_target hu.2) (by rwa [χ.right_inv hu.2])
  rw [χ.right_inv hu.2] at h
  exact h.symm

theorem clock_smoothAt (hd : d.Smooth) (hd' : d'.Smooth) (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hχ : χ ∈ maximalAtlas S ∞ D.M) (hx : x ∈ χ.source) (hr : r ∈ Ioo 0 b)
    (he : Match I I' g g' t t' ι ι' a e) (hsrc : F (r,x) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => t' (e (F (z.1,χ.symm z.2)))) (r,χ x) := by
  let Y := fun z : ℝ × X => F (z.1,χ.symm z.2)
  have hm : Y (r,χ x) ∈ e.source := by simpa [Y,χ.left_inv hx] using hsrc
  have hi := he.isometry.smooth.contMDiffAt (e.open_source.mem_nhds hm)
  exact contMDiffAt_iff_contDiffAt.mp (((d'.smooth_product hd').2.1.clock_smooth _).comp
    (r,χ x) (hi.comp (r,χ x) (product_smoothAt d hd hJ hχ hx hr)))

theorem clock_nonzero (hd : d.Smooth) (hd' : d'.Smooth) (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1)
    (hχ : χ ∈ maximalAtlas S ∞ D.M) (hx : x ∈ χ.source) (hr : r ∈ Ioo 0 b)
    (he : Match I I' g g' t t' ι ι' a e) (hsrc : F (r,x) ∈ e.source) :
    fderiv ℝ (fun z : ℝ × X => t' (e (F (z.1,χ.symm z.2)))) (r,χ x) (1,0) ≠ 0 := by
  let φ := fun z : ℝ × X => t' (e (F (z.1,χ.symm z.2)))
  have ht := hJ (Ioo_subset_Icc_self hr)
  obtain ⟨q,hq,hpos⟩ := speed_bound d d' he hu ht hsrc
  have hv : HasDerivAt (fun v => (v,χ x)) (1,0) r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const _ _)
  have hf : ContDiffAt ℝ ∞ φ (r,χ x) := clock_smoothAt d d' hd hd' hJ hχ hx hr he hsrc
  have hq' := hq.hasDerivAt (mem_of_superset (Icc_mem_nhds hr.1 hr.2) hJ)
  have hh : HasDerivAt (φ ∘ fun v => (v,χ x)) q r := by
    simpa only [φ,Function.comp_def,χ.left_inv hx] using hq'
  have hv' := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hv
  exact hv'.unique hh |>.trans_ne (((d.product.rate_positive d.space x).positive r ht).trans_le hpos).ne'

end Curvature.Registration.WaveHit
