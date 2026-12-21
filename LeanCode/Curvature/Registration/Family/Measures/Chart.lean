import Curvature.Registration.Family.Measures.Link

/-!
# The level patch in the original leaf

For `st:fm195-2:strip-energy` and `st:a20-low-transfer-masks:balance`,
place the same two free coordinates on the spatial regular level and
the embedded section in the reference leaf. The section value is
fixed throughout.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.UnitPhase.Face
open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open Coarea NullSetting

local notation "S" => 𝓘(ℝ,X)

variable {terminal : Bool} {R : UnitSlab terminal} (P : UnitPhase R) (θ : Sphere) (v : ℝ)
    {O : Bel.OpticalChart} (T : Link R O) {Q : Bel.Phase O}
    (C : Bel.Phase.Patch Q v) (r : R.J) (hr : r.val ∈ O.times)

def point : (P.setting θ).sectionDomain r v := by
  let x := (P.chart θ r).symm (v • (θ : X))
  refine ⟨x,mem_univ _,?_⟩
  change P.u θ x.val = v
  rw [← P.chart_value θ r x,show x = _ from rfl,Diffeomorph.apply_symm_apply,
    real_inner_smul_right,real_inner_self_eq_norm_sq,
    show ‖(θ : X)‖ = 1 from norm_eq_of_mem_sphere θ,one_pow,mul_one]

local notation "B" => C.spatialParam r.val
local notation "σ" => Bel.Phase.split
local notation "E" => T.leaf r

include hr in
theorem on_chart {x : X} (hx : x ∈ (B).e.target) : (r.val,x) ∈ O.O :=
  O.O_eq.ge ⟨(C.target hx).1,hr⟩

include hr in
theorem on_slice {y : Plane} (hy : y ∈ (B).Y) : C.slice r.val y ∈ O.O :=
  on_chart v C r hr ((B).X_mem hy)

def chart (hr : r.val ∈ O.times) : OpenPartialHomeomorph (R.Slice r) X where
  toFun p := σ ((B).e.symm ((E).symm p))
  invFun x := E ((B).e ((σ).symm x))
  source := (E).target ∩ (E).symm ⁻¹' (B).e.target
  target := (σ).symm ⁻¹' (B).e.source
  map_source' p hp := by
    change (σ).symm (σ ((B).e.symm ((E).symm p))) ∈ (B).e.source
    rw [(σ).symm_apply_apply]
    exact (B).e.map_target hp.2
  map_target' x hx := by
    have hh := (B).e.map_source hx
    have hs := T.leaf_source r (on_chart v C r hr hh)
    refine ⟨(E).map_source hs,?_⟩
    change (E).symm (E ((B).e ((σ).symm x))) ∈ (B).e.target
    rw [(E).left_inv hs]
    exact hh
  left_inv' p hp := by
    rw [(σ).symm_apply_apply,(B).e.right_inv hp.2,(E).right_inv hp.1]
  right_inv' x hx := by
    have hs := T.leaf_source r (on_chart v C r hr ((B).e.map_source hx))
    rw [(E).left_inv hs,(B).e.left_inv hx,(σ).apply_symm_apply]
  open_source := (E).isOpen_inter_preimage_symm (B).e.open_target
  open_target := (B).e.open_source.preimage (σ).symm.continuous
  continuousOn_toFun := (σ).continuous.comp_continuousOn
    ((B).e.continuousOn_symm.comp ((E).continuousOn_symm.mono inter_subset_left)
      inter_subset_right)
  continuousOn_invFun := (E).continuousOn.comp
    ((B).e.continuousOn.comp (σ).symm.continuous.continuousOn (mapsTo_preimage _ _))
    (fun _ hx => T.leaf_source r (on_chart v C r hr ((B).e.map_source hx)))

theorem chart_smooth : chart v T C r hr ∈ maximalAtlas S ∞ (R.Slice r) := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(σ).contDiff.contMDiff.comp_contMDiffOn
      ((B).inverse.contMDiffOn.comp ((T.leaf_inverse r).mono inter_subset_left)
        inter_subset_right),
    (T.leaf_smooth r).comp
      ((B).smooth.contMDiffOn.comp (σ).symm.contDiff.contMDiff.contMDiffOn
        (mapsTo_preimage _ _))
      (fun _ hx => T.leaf_source r (on_chart v C r hr ((B).e.map_source hx)))⟩

def sectionChart (hu : EqOn Q.u (P.u θ ∘ T.Y) O.O) (hr : r.val ∈ O.times) :
    SliceChart (V := X) ℝ Plane ((P.setting θ).sectionDomain r v) where
  chart := chart v T C r hr
  smooth := chart_smooth v T C r hr
  split := (σ).symm
  level := 0
  slice p hp := by
    let x := (E).symm p
    have hx : x ∈ (B).e.target := hp.2
    have hz := on_chart v C r hr hx
    have he := (B).level _ ((B).e.map_target hx)
    rw [(B).e.right_inv hx] at he
    change Q.extension (r.val,x) - v = ((B).e.symm x).1 at he
    rw [Q.extension_eq hz,hu hz,Function.comp_apply,← T.leaf_apply r x hz,
      show x = _ from rfl,(E).right_inv hp.1] at he
    change (p ∈ univ ∧ P.u θ p.val = v) ↔ ((σ).symm (σ ((B).e.symm x))).1 = 0
    rw [(σ).symm_apply_apply,← he,sub_eq_zero,and_iff_right (mem_univ _)]

variable (hu : EqOn Q.u (P.u θ ∘ T.Y) O.O)
local notation "Z" => sectionChart P θ v T C r hu hr

theorem target : (Z).target = (B).Y := by
  ext y
  change (σ).symm (σ (0,y)) ∈ (B).e.source ↔ y ∈ (B).Y
  rw [(σ).symm_apply_apply,(B).source,mem_prod,and_iff_right
    (show (0:ℝ) ∈ Ioo (-(B).ε) (B).ε from ⟨neg_neg_of_pos (B).pos,(B).pos⟩)]

theorem in_source (x : (P.setting θ).sectionDomain r v)
    (hx : T.read x.val.val ∈ T.K) (hc : T.read x.val.val ∈ C.e.target) :
    x ∈ (Z).source := by
  let y := (T.read x.val.val).2
  have he : T.read x.val.val = (r.val,y) := Prod.ext
    ((T.read_clock hx).trans x.val.property) rfl
  have hy : y ∈ O.spatialSlice r.val := show (r.val,y) ∈ O.O from he ▸ T.sub hx
  have hi : E y = x.val :=
    Subtype.ext ((T.leaf_apply r _ hy).trans ((congrArg T.Y he.symm).trans (T.right _ hx)))
  have hs := T.leaf_source r hy
  change x.val ∈ (E).target ∧ (E).symm x.val ∈ (B).e.target
  rw [← hi,(E).left_inv hs]
  exact ⟨(E).map_source hs,show (r.val,y) ∈ C.e.target from he ▸ hc⟩

theorem section_param {y : Plane} (hy : y ∈ (B).Y) :
    (P.setting θ).sectionInclusion r v ((Z).inverseParam (point P θ v r) y) =
      T.Y (C.slice r.val y) := by
  rw [sectionInclusion,Function.comp_apply,(Z).inverseParam_apply _ ((target P θ v T C r hr hu).ge hy)]
  change (E ((B).e ((σ).symm (σ (0,y))))).val = _
  rw [(σ).symm_apply_apply]
  exact T.leaf_apply _ _ (on_slice v C r hr hy)

end Curvature.Registration.UnitPhase.Face
