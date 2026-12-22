import Curvature.Dispersive.Phase.Angular
import Curvature.Exterior.ScaledPhase.Germs
import Curvature.Optical.NormalizedPhase.RayEquations
import Curvature.Optical.NormalizedPhase.Velocity

/-!
# Joint smoothness on an open set of angles

For the last part of Lemma `st:fd119-1:slice-transport`. `SmoothAngles I O f` is smoothness on
`I × X × O` by local extensions, tested in every chart of the sphere. An angular
derivative in a chart is the coordinate derivative in the direction `chartVelocity`, which
depends smoothly on the angle. Hence the components of `d_ωU` in any smooth tangent frame
are jointly smooth.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space ChartPlane planeAt)
open NormalData (Event Family Model)
open Dispersive (angularD angularD_of_line line line_zero line_continuous)
open Initial.Coercivity (radial radial_smooth radial_unit)
open Exterior.ScaledPhase (germ_pair)
open Parabolic (spatialDeriv)
open Slab (side Germ)

local notation "𝒜" => maximalAtlas 𝓘(ℝ,ChartPlane) ∞ Sphere

section Velocity

/-- The velocity in the chart ξ of the curve through θ with tangent v. -/
def chartVelocity (ξ : OpenPartialHomeomorph Sphere ChartPlane) (θ : Sphere) (v : Space) :
    ChartPlane := fderiv ℝ (ξ ∘ radial) θ.val v

variable {ξ : OpenPartialHomeomorph Sphere ChartPlane} (hξ : ξ ∈ 𝒜) {θ : Sphere}
    (hθ : θ ∈ ξ.source)
include hξ hθ

theorem chart_radial_smooth : ContDiffAt ℝ ∞ (ξ ∘ radial) θ.val := by
  have h : ContMDiffAt (𝓡 2) 𝓘(ℝ,ChartPlane) ∞ ξ (radial θ.val) := by
    rw [radial_unit]
    exact contMDiffAt_of_mem_maximalAtlas hξ hθ
  exact (h.comp θ.val (radial_smooth θ)).contDiffAt

/-- The angular derivative in an arbitrary chart of the sphere. -/
theorem angularD_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F}
    (hf : DifferentiableAt ℝ (f ∘ ξ.symm) (ξ θ)) (v : planeAt θ) :
    angularD f θ v = fderiv ℝ (f ∘ ξ.symm) (ξ θ) (chartVelocity ξ θ v.val) := by
  have he : f =ᶠ[𝓝 θ] (f ∘ ξ.symm) ∘ ξ :=
    Filter.mem_of_superset (ξ.open_source.mem_nhds hθ) fun ν hν =>
      congrArg f (ξ.left_inv hν).symm
  have hm : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) f θ :=
    (hf.mdifferentiableAt.comp θ
      ((contMDiffAt_of_mem_maximalAtlas hξ hθ).mdifferentiableAt
        (by simp))).congr_of_eventuallyEq he
  refine angularD_of_line hm ?_
  have hc : HasDerivAt (fun s : ℝ => θ.val + s • v.val) v.val 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v.val).const_add θ.val
  have hr : HasDerivAt (fun s => ξ (line θ v s)) (chartVelocity ξ θ v.val) 0 := by
    have hd := ((chart_radial_smooth hξ hθ).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt_of_eq (0:ℝ) hc (by simp)
  have hl := line_continuous θ v
  rw [ContinuousAt,line_zero] at hl
  have hk := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hr (by rw [line_zero])
  exact hk.congr_of_eventuallyEq (hl.eventually he)

end Velocity

/-- Smoothness on `I × X × O` by local extensions, in the charts of the angles. -/
def SmoothAngles {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (I : Set ℝ) (O : Set Sphere) (f : ℝ × X × Sphere → Y) : Prop :=
  ∀ ξ ∈ 𝒜, ∀ t ∈ I, ∀ (x : X), ∀ θ ∈ ξ.source, θ ∈ O →
    Germ I (fun z : ℝ × X × ChartPlane => f (z.1,z.2.1,ξ.symm z.2.2)) (t,x,ξ θ)

namespace SmoothAngles

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {I : Set ℝ} {O : Set Sphere} {f : ℝ × X × Sphere → Y} {g : ℝ × X × Sphere → Z}

/-- A function smooth jointly with the angle is smooth at each angle. -/
theorem fixed (hf : SmoothAngles I O f) {θ : Sphere} (hθ : θ ∈ O) :
    Slab.Smooth I (fun p : ℝ × X => f (p.1,p.2,θ)) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  let ξ := chartAt ChartPlane θ
  have hs : θ ∈ ξ.source := mem_chart_source _ _
  have hg := hf ξ (chart_mem_maximalAtlas θ) t ht x θ hs hθ
  have hb : ContDiff ℝ ∞ (fun p : ℝ × X => (p.1,p.2,ξ θ)) := by fun_prop
  have hh := Slab.Germ.precomp (a := fun p : ℝ × X => (p.1,p.2,ξ θ)) (p := (t,x)) hg isOpen_univ
    (mem_univ _) hb.contDiffOn fun p hp => ⟨hp.1,mem_univ _⟩
  refine hh.congr (.of_forall fun p => ?_)
  change f (p.1,p.2,ξ.symm (ξ θ)) = _
  rw [ξ.left_inv hs]

theorem pair (hf : SmoothAngles I O f) (hg : SmoothAngles I O g) :
    SmoothAngles I O (fun z => (f z,g z)) :=
  fun ξ hξ t ht x θ hs hθ => germ_pair (hf ξ hξ t ht x θ hs hθ) (hg ξ hξ t ht x θ hs hθ)

theorem map {a : Y → Z} (ha : ContDiff ℝ ∞ a) (hf : SmoothAngles I O f) :
    SmoothAngles I O (fun z => a (f z)) := fun ξ hξ t ht x θ hs hθ =>
  (hf ξ hξ t ht x θ hs hθ).postcomp ⟨ht,mem_univ _⟩ isOpen_univ (mem_univ _) ha.contDiffOn

theorem congr {f' : ℝ × X × Sphere → Y} (hO : IsOpen O) (hf : SmoothAngles I O f)
    (he : ∀ t ∈ I, ∀ x, ∀ θ ∈ O, f' (t,x,θ) = f (t,x,θ)) : SmoothAngles I O f' := by
  intro ξ hξ t ht x θ hs hθ
  refine (hf ξ hξ t ht x θ hs hθ).congr ?_
  have hc : ContinuousAt (fun z : ℝ × X × ChartPlane => ξ.symm z.2.2) (t,x,ξ θ) :=
    (ξ.continuousAt_symm (ξ.map_source hs)).comp (f := fun z : ℝ × X × ChartPlane => z.2.2)
      (by fun_prop)
  have hn : ∀ᶠ z : ℝ × X × ChartPlane in 𝓝 (t,x,ξ θ), ξ.symm z.2.2 ∈ O := by
    refine hc (hO.mem_nhds ?_)
    change ξ.symm (ξ θ) ∈ O
    rwa [ξ.left_inv hs]
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with z h1 h2
  exact (he z.1 h2.1 z.2.1 _ h1).symm

/-- Substitution of a jointly smooth map in the spatial variable. -/
theorem substitute {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k : ℝ × Z × Sphere → W} (hk : SmoothAngles I O k) (hg : SmoothAngles I O g) :
    SmoothAngles I O (fun z => k (z.1,g z,z.2.2)) := by
  intro ξ hξ t ht x θ hs hθ
  have h1 := hg ξ hξ t ht x θ hs hθ
  have h2 := hk ξ hξ t ht (g (t,x,θ)) θ hs hθ
  have hv : Germ I (fun z : ℝ × X × ChartPlane => z.2.2) (t,x,ξ θ) :=
    ⟨univ,_,isOpen_univ,mem_univ _,(contDiff_snd.comp contDiff_snd).contDiffOn,.rfl⟩
  have h3 := germ_pair h1 hv
  have h4 : Germ I (fun z : ℝ × Z × ChartPlane => k (z.1,z.2.1,ξ.symm z.2.2))
      ((t,x,ξ θ).1,(fun z : ℝ × X × ChartPlane =>
        (g (z.1,z.2.1,ξ.symm z.2.2),z.2.2)) (t,x,ξ θ)) := by
    dsimp only
    rwa [ξ.left_inv hs]
  exact Slab.Germ.substitute (f := fun z : ℝ × Z × ChartPlane => k (z.1,z.2.1,ξ.symm z.2.2))
    (a := fun z : ℝ × X × ChartPlane => (g (z.1,z.2.1,ξ.symm z.2.2),z.2.2)) h4 h3
    ⟨ht,mem_univ _⟩ Subset.rfl

/-- Evaluation at a fixed time of the interval, kept constant in time. -/
theorem freeze (hf : SmoothAngles I O f) {s : ℝ} (hs : s ∈ I) :
    SmoothAngles I O (fun z => f (s,z.2)) := by
  intro ξ hξ t ht x θ hs' hθ
  have hb : ContDiff ℝ ∞ (fun z : ℝ × X × ChartPlane => (s,z.2)) := by fun_prop
  exact Slab.Germ.precomp (a := fun z : ℝ × X × ChartPlane => (s,z.2)) (p := (t,x,ξ θ))
    (hf ξ hξ s hs x θ hs' hθ) isOpen_univ (mem_univ _) hb.contDiffOn
    fun p hp => ⟨hs,mem_univ _⟩

end SmoothAngles

/-- Orthonormal bases of the tangent planes, smooth over an open set of angles. -/
structure SmoothFrame (O : Set Sphere)
    (e : ∀ θ : Sphere, OrthonormalBasis (Fin 2) ℝ (planeAt θ)) : Prop where
  isOpen : IsOpen O
  smooth : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ,Space) ∞ (fun θ => (e θ i).val) O

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}

theorem Phase.smooth_angles (h : Phase P U) (O : Set Sphere) : SmoothAngles I O U := by
  intro ξ hξ t ht x θ hs _
  exact Slab.product_iff.mp h.smooth (chartAt Space x) (chart_mem_maximalAtlas _) ξ hξ t ht x
    (mem_chart_source _ _) θ hs

/-- The components of the angular derivative in a smooth frame. -/
theorem Phase.smooth_label (h : Phase P U) {O : Set Sphere}
    {e : ∀ θ : Sphere, OrthonormalBasis (Fin 2) ℝ (planeAt θ)} (he : SmoothFrame O e) (i : Fin 2) :
    SmoothAngles I O (fun z => P.f U (z.1,z.2.1) z.2.2 (e z.2.2 i)) := by
  intro ξ hξ t ht x θ hs hθ
  let a := fun z : ℝ × Model => U (z.1,z.2.1,ξ.symm z.2.2)
  have hz : (t,x,ξ θ) ∈ side I Model := ⟨ht,mem_univ _⟩
  have ha : Germ I a (t,x,ξ θ) := h.smooth_angles O ξ hξ t ht x θ hs hθ
  let D : Set ChartPlane := ξ.target ∩ ξ.symm ⁻¹' O
  have hD : IsOpen D := ξ.isOpen_inter_preimage_symm he.isOpen
  let w := fun y : ChartPlane => chartVelocity ξ (ξ.symm y) (e (ξ.symm y) i).val
  have hw : ContDiffOn ℝ ∞ w D := by
    intro y hy
    have hy' := ξ.map_target hy.1
    have h1 : ContMDiffAt 𝓘(ℝ,ChartPlane) (𝓡 2) ∞ ξ.symm y :=
      (contMDiffOn_symm_of_mem_maximalAtlas hξ).contMDiffAt (ξ.open_target.mem_nhds hy.1)
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Sphere → Space) (ξ.symm y) :=
      contMDiff_coe_sphere.contMDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun y => (ξ.symm y).val) y := (h2.comp y h1).contDiffAt
    have h4 : ContDiffAt ℝ ∞ (fun y => (e (ξ.symm y) i).val) y :=
      (((he.smooth i).contMDiffAt (he.isOpen.mem_nhds hy.2)).comp y h1).contDiffAt
    have h5 : ContDiffAt ℝ ∞ (fderiv ℝ (ξ ∘ radial)) (ξ.symm y).val :=
      (chart_radial_smooth hξ hy').fderiv_right (by simp)
    exact ((h5.comp y h3).clm_apply h4).contDiffWithinAt
  have hθ' : ξ θ ∈ D := ⟨ξ.map_source hs,by change ξ.symm (ξ θ) ∈ O; rwa [ξ.left_inv hs]⟩
  have hv : Germ I (fun z : ℝ × Model => w z.2.2) (t,x,ξ θ) := by
    refine ⟨{z | z.2.2 ∈ D},_,hD.preimage (continuous_snd.comp continuous_snd),hθ',?_,.rfl⟩
    exact hw.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun z hz => hz
  have hp := (germ_pair ha.spatial hv).postcomp
    (a := fun z : (Model →L[ℝ] ℝ) × ChartPlane => z.1 (0,z.2)) hz isOpen_univ (mem_univ _)
    (contDiff_fst.clm_apply (contDiff_const.prodMk contDiff_snd)).contDiffOn
  refine hp.congr ?_
  have hn : ∀ᶠ z in 𝓝[side I Model] (t,x,ξ θ), z.2.2 ∈ D :=
    mem_nhdsWithin_of_mem_nhds ((hD.preimage (continuous_snd.comp continuous_snd)).mem_nhds hθ')
  filter_upwards [hn,self_mem_nhdsWithin] with z h1 h2
  have h3 := ξ.map_target h1.1
  have hg : Germ I a z := by
    have hk := h.smooth_angles O ξ hξ z.1 h2.1 z.2.1 (ξ.symm z.2.2) h3 h1.2
    rwa [ξ.right_inv h1.1] at hk
  have hd : DifferentiableAt ℝ (fun y => a (z.1,y)) z.2 :=
    (Exterior.ScaledPhase.germ_spatial h2.1 hg).differentiableAt (by simp)
  have hc : HasFDerivAt (fun y => a (z.1,z.2.1,y))
      ((spatialDeriv a z).comp (.inr ℝ Space ChartPlane)) z.2.2 := by
    have hd' : HasFDerivAt (fun y : Model => a (z.1,y)) (spatialDeriv a z) (z.2.1,z.2.2) :=
      hd.hasFDerivAt
    exact hd'.comp z.2.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.2.1 z.2.2)
  have hc' : HasFDerivAt ((fun ν => U (z.1,z.2.1,ν)) ∘ ξ.symm)
      ((spatialDeriv a z).comp (.inr ℝ Space ChartPlane)) (ξ (ξ.symm z.2.2)) := by
    rw [ξ.right_inv h1.1]
    exact hc
  have hq := angularD_chart hξ h3 hc'.differentiableAt (e (ξ.symm z.2.2) i)
  rw [hc'.fderiv] at hq
  exact hq.symm

end Curvature.Optical.NormalizedPhase
