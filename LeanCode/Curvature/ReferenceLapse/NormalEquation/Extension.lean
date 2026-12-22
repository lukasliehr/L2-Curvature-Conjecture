import Curvature.Geometry.NormalLapse.Extension
import Curvature.Optical.AngularGeometry.PhaseFields
import Curvature.ReferenceLapse.NormalEquation.Momentum

/-!
# Blocks extending a normal slab

For `st:fd154-1:normal-equation`. Near every point of the slab, the ones on an included face too,
the lapse and the slice metric in a product chart are restrictions of a smooth block on an open
set. On the slab the second form, the mean curvature and the Ricci tensor of the block are those of
the slab.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse.NormalEquation
open Atlas (coefficients coefficients_apply differential)
open Chart (Form Lin traceL traceL_eq_sum)
open Harmonic (X)
open NormalFoliation (slice space spaceL time k normalD)
open Optical.AngularGeometry (NormalSlab)
open Optical.AngularGeometry.NormalSlab
open Optical.ClosedData (productForm productForm_apply productForm_smooth coords)
open Optical.Slab (side)

local notation "I" => 𝓘(ℝ,X)

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {χ : OpenPartialHomeomorph M X} {W : Set (ℝ × X)} {n : ℝ × X → ℝ} {h : ℝ × X → Form X}
    {g : ℝ × X → Form (ℝ × X)} {z : ℝ × X} {t : ℝ} {x : M}

/-- A block on an open set which agrees with the slab in a product chart. -/
structure Extends (D : NormalSlab J X M) (χ : OpenPartialHomeomorph M X) (W : Set (ℝ × X))
    (n : ℝ × X → ℝ) (h : ℝ × X → Form X) (g : ℝ × X → Form (ℝ × X)) : Prop where
  atlas : χ ∈ maximalAtlas I ∞ M
  sub : W ⊆ univ ×ˢ χ.target
  block : NormalFoliation.Block W n h g
  lapse : EqOn n (D.lapseIn χ) (side J.carrier X ∩ W)
  spatial : EqOn h (D.spatialIn χ) (side J.carrier X ∩ W)
  metric : EqOn g (D.metricIn χ) (side J.carrier X ∩ W)

/-- Every point of the slab has a block extending it in a given chart. -/
theorem exists_extension (D : NormalSlab J X M) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target) :
    ∃ (W : Set (ℝ × X)) (n : ℝ × X → ℝ) (h : ℝ × X → Form X) (g : ℝ × X → Form (ℝ × X)),
      z ∈ W ∧ Extends D χ W n h g := by
  have hn := D.smooth_n χ hχ z.1 hz.1 _ (χ.map_target hz.2)
  have hh := D.smooth_h χ hχ z.1 hz.1 _ (χ.map_target hz.2)
  rw [χ.right_inv hz.2] at hn hh
  obtain ⟨U₁,m,ho₁,hz₁,hm,he₁⟩ := hn.open_extension
  obtain ⟨U₂,b,ho₂,hz₂,hb,he₂⟩ := hh.open_extension
  let L : Lin (Form X) (Form X) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let s : ℝ × X → Form X := fun y => (1/2:ℝ) • (b y + L (b y))
  have hs (y : ℝ × X) (u v : X) : s y u v = (1/2:ℝ) * (b y u v + b y v u) := rfl
  have hsm : ContDiffOn ℝ ∞ s U₂ :=
    (hb.add (L.contDiff.comp_contDiffOn hb)).const_smul (1/2:ℝ)
  let V := (U₁ ∩ U₂) ∩ univ ×ˢ χ.target
  have hV : IsOpen V := (ho₁.inter ho₂).inter (isOpen_univ.prod χ.open_target)
  let A : ℝ × X → Form (ℝ × X) := fun y => productForm (m y) (s y)
  have hA : ContDiffOn ℝ ∞ A V := productForm_smooth
    (hm.mono fun _ hy => hy.1.1) (hsm.mono fun _ hy => hy.1.2)
  have hsymm : ∀ y ∈ V, ∀ v w, A y v w = A y w v := fun y _ v w => by
    simp only [A,productForm_apply,hs]
    ring
  have hN {y : ℝ × X} (hy : y ∈ side J.carrier X ∩ V) : m y = D.lapseIn χ y :=
    he₁ ⟨hy.1,hy.2.1.1⟩
  have hS {y : ℝ × X} (hy : y ∈ side J.carrier X ∩ V) : s y = D.spatialIn χ y := by
    have h₀ : b y = D.spatialIn χ y := he₂ ⟨hy.1,hy.2.1.2⟩
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    rw [hs,h₀,D.spatialIn_symm ⟨hy.1.1,hy.2.2.2⟩ hχ v u]
    ring
  have hB (y : ℝ × X) : NormalLapse.timeBlock (A y) = -(m y)^2 := by
    simp [NormalLapse.timeBlock,A,productForm_apply,time]
  have hC (y : ℝ × X) : NormalLapse.spatialBlock (A y) = s y := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    simp [NormalLapse.spatialBlock_apply,A,productForm_apply,space]
  have hzV : z ∈ side J.carrier X ∩ V := ⟨⟨hz.1,mem_univ _⟩,⟨hz₁,hz₂⟩,mem_univ _,hz.2⟩
  obtain ⟨W,hW,hzW,B⟩ := NormalLapse.extend_block hV hzV.2 hA hsymm
    (by rw [hB,hN hzV]; exact neg_neg_of_pos (pow_pos (D.lapseIn_pos hz) 2))
    (fun v hv => by rw [hC,hS hzV]; exact D.spatialIn_pos hz hχ v hv)
  refine ⟨W,_,_,_,hzW,hχ,fun _ hy => (hW hy).2,B,fun y hy => ?_,fun y hy => ?_,fun y hy => ?_⟩
  · have hy' : y ∈ side J.carrier X ∩ V := ⟨hy.1,hW hy.2⟩
    rw [hB,neg_neg,hN hy',Real.sqrt_sq (D.lapseIn_pos ⟨hy.1.1,hy'.2.2.2⟩).le]
  · exact (hC y).trans (hS ⟨hy.1,hW hy.2⟩)
  · have hy' : y ∈ side J.carrier X ∩ V := ⟨hy.1,hW hy.2⟩
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    rw [NormalLapse.diagonalBlock_apply,hB,hC,hS hy',hN hy',D.metricIn_apply]

/-- The Ricci form depends on the germ of the metric. -/
theorem ricci_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g g' : E → Form E} {x : E} (he : g =ᶠ[𝓝 x] g') : Chart.ricci g x = Chart.ricci g' x := by
  have hc : Chart.christoffel g =ᶠ[𝓝 x] Chart.christoffel g' := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    change g =ᶠ[𝓝 y] g' at hy
    rw [Chart.christoffel,Chart.christoffel,hy.eq_of_nhds,hy.fderiv_eq]
  rw [Chart.ricci,Chart.ricci,Chart.ricciEnd,Chart.ricciEnd,Chart.curvatureOp,Chart.curvatureOp,
    hc.eq_of_nhds,hc.fderiv_eq]

namespace Extends
variable {D : NormalSlab J X M} (e : Extends D χ W n h g)
include e

theorem unique : UniqueDiffOn ℝ (side J.carrier X ∩ W) :=
  (side_unique J X).inter e.block.isOpen

theorem mem_target (hz : z ∈ side J.carrier X ∩ W) : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target :=
  ⟨hz.1.1,(e.sub hz.2).2⟩

/-- One-sided differentials on the slab are the differentials of the extension. -/
theorem within {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : ℝ × X → F}
    (he : EqOn u v (side J.carrier X ∩ W)) (hu : ContDiffOn ℝ ∞ u W)
    (hz : z ∈ side J.carrier X ∩ W) : fderivWithin ℝ v (side J.carrier X) z = fderiv ℝ u z := by
  have hn : v =ᶠ[𝓝[side J.carrier X] z] u := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (e.block.isOpen.mem_nhds hz.2)]
      with y hy hy' using (he ⟨hy,hy'⟩).symm
  rw [hn.fderivWithin_eq (he hz).symm]
  exact ((hu.contDiffAt (e.block.isOpen.mem_nhds hz.2)).differentiableAt (by simp)).fderivWithin
    (side_unique J X z hz.1)

theorem connection (hz : z ∈ side J.carrier X ∩ W) :
    D.ΓIn χ z = Chart.christoffel g z := by
  rw [ΓIn,Chart.christoffel,e.within e.metric e.block.ambient.smooth hz,← e.metric hz]

/-- The derivative of the normal field within the slab. -/
theorem normal_derivative (hz : z ∈ side J.carrier X ∩ W) (u : X) :
    D.covIn χ (D.TIn χ) z (0,u) = normalD n g z u := by
  have he : EqOn (NormalFoliation.normal n) (D.TIn χ) (side J.carrier X ∩ W) := fun y hy => by
    rw [NormalFoliation.normal,TIn,e.lapse hy,time,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
  rw [covIn,e.within he e.block.normal_smooth hz,e.connection hz,← he hz]
  rfl

variable [IsManifold I ∞ M]

/-- The second form of the extension is the one of the slab. -/
theorem second (hz : z ∈ side J.carrier X ∩ W) :
    k n g z = coefficients χ (fun x => D.k (z.1,x)) z.2 := by
  have ht := e.mem_target hz
  let p : ℝ × M := (z.1,χ.symm z.2)
  have hx : p.2 ∈ χ.source := χ.map_target ht.2
  have hc : coords χ p = z := Prod.ext rfl (χ.right_inv ht.2)
  have hc' : χ p.2 = z.2 := χ.right_inv ht.2
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have hr : EqOn (rep χ D.T) (D.TIn χ) (region J χ) := fun y hy => by
    obtain ⟨q,_,hy',rfl⟩ := Optical.AngularGeometry.region_point hy
    rw [rep_coords hy',Optical.AngularGeometry.PositivePhase.frame_T e.atlas hy']
  rw [← hc',coefficients_apply e.atlas hx]
  change _ = -D.metric p (D.cov p D.T (0,(differential e.atlas hx).symm u))
    (0,(differential e.atlas hx).symm v)
  rw [← D.metricIn_frame e.atlas hx,D.cov_chart D.smooth_T e.atlas ht.1 hx,
    covIn_congr D hr (mem_region.mpr ⟨ht.1,χ.map_source hx⟩),hc,frame_apply e.atlas hx,
    frame_apply e.atlas hx]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [e.normal_derivative hz,← e.metric hz]
  rfl

/-- The slices of the extension represent the slice metric and the second form. -/
theorem represents (ht : t ∈ J.carrier) (hx : x ∈ χ.source) (hz : (t,χ x) ∈ W) :
    Represents n h g χ t (D.h t) (fun y => D.k (t,y)) x := by
  have hn : ∀ᶠ y in 𝓝 (χ x), (t,y) ∈ side J.carrier X ∩ W := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (e.block.isOpen.mem_nhds hz)] with y hy using ⟨⟨ht,mem_univ _⟩,hy⟩
  refine ⟨e.atlas,hx,?_,?_⟩
  · filter_upwards [hn] with y hy using e.spatial hy
  · filter_upwards [hn] with y hy using e.second hy

/-- A maximal slab has an extension with zero mean curvature on the slab. -/
theorem mean_zero (hm : D.Maximal) (hz : z ∈ side J.carrier X ∩ W) :
    NormalFoliation.mean h (k n g) z = 0 := by
  have ht := e.mem_target hz
  let x := χ.symm z.2
  have hx : x ∈ χ.source := χ.map_target ht.2
  have hc : (z.1,χ x) = z := Prod.ext rfl (χ.right_inv ht.2)
  have hG := D.riemannian z.1 ht.1
  have r := e.represents ht.1 hx (hc ▸ hz.2)
  obtain ⟨b,hb⟩ := DivCurl.frame_nonempty hG (by simp [X]) x
  have h₁ := r.trace_eq hG e.block (hc ▸ hz.2)
  have h₂ : D.mean (z.1,x) = Initial.trace hG (fun y => D.k (z.1,y)) x := by
    have h₃ : Matrix.of (fun i j => hG.flat x (b i) (b j)) = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hb i j
    have hi : (D.h z.1 x).IsInvertible := (hG.toSmoothMetric.invertible x)
    rw [Initial.trace_components _ _ b,Initial.inverseGram,h₃,inv_one,NormalSlab.mean]
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
    refine (traceL_eq_sum _ b).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (hb.coord _ i).symm.trans ?_
    exact DFunLike.congr_fun (hi.self_apply_inverse (D.k (z.1,x) (b i))) (b i)
  rw [← hc,← h₁,← h₂]
  exact hm (z.1,x) ht.1

/-- A vacuum slab has an extension whose Ricci form is zero on the slab, the faces included. -/
theorem ricci_on (hv : D.Vacuum) (hz : z ∈ side J.carrier X ∩ W) : Chart.ricci g z = 0 := by
  let S := interior (side J.carrier X) ∩ W
  have h₀ : ∀ y ∈ S, Chart.ricci g y = 0 := fun y hy => by
    have hn : g =ᶠ[𝓝 y] D.metricIn χ := by
      filter_upwards [(isOpen_interior.inter e.block.isOpen).mem_nhds hy] with w hw
        using e.metric ⟨interior_subset hw.1,hw.2⟩
    rw [ricci_congr hn]
    exact chart_ricci hv e.atlas (isOpen_univ (X := ℝ)) y
      ⟨hy.1,mem_univ _,(e.sub hy.2).2⟩
  have hc : z ∈ closure S := by
    have h := side_dense J X hz.1
    exact mem_closure_iff_nhds.mpr fun V hV => by
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp h (V ∩ W)
        (inter_mem hV (e.block.isOpen.mem_nhds hz.2))
      exact ⟨y,hy.1,hy',hy.2⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hc
  have ht : Tendsto (Chart.ricci g) (𝓝[S] z) (𝓝 (Chart.ricci g z)) :=
    ((e.block.ambient.smooth_ricci.continuousOn.continuousAt
      (e.block.isOpen.mem_nhds hz.2)).continuousWithinAt).tendsto
  have ht' : Tendsto (Chart.ricci g) (𝓝[S] z) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (h₀ y hy).symm)
  exact tendsto_nhds_unique ht ht'

end Extends
end Curvature.ReferenceLapse.NormalEquation
