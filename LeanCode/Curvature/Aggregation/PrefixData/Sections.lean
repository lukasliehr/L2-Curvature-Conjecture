import Curvature.Aggregation.PrefixData.Basic
import Curvature.Heat.PlaneScalar.Tests
import Curvature.Heat.Resolutions.Strong
import Curvature.Optical.Alignment.FaceFrame
import Curvature.Optical.Bootstrap.Prefix.Cap
import Curvature.Strategy.Selected.Gluing

/-!
# Section forms on the own faces

For field (3) of `st:zp-s147:prefix-data`. In the planar labels of a transported chart a physical
section is the plane with the metric `γ`, and its area is the measure of this metric. Its scalar
gradient form and its connection form on screen tensors are closed. The connection is the
projection of the spacetime connection to the screen. One pair of heat profiles gives the blocks
`P_{-1} = Q_{-1}` and `P_l = Q_l-Q_{l-1}` on every section.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (ClosedForm coord)
open Heat.Plane (Comparable)
open Initial.Annulus (Parameters)
open Optical.Alignment (FaceSetting.lift face_along face_tangent_space lift_smooth slabConn)
open Optical.Bootstrap (Root.leaf)
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (metric_slice)
open Optical.Transported (Along.At Along.cov Along.tangent)
open Parabolic (spatialDeriv)
open Strategy.Provisional
open Strategy.Selected (classAt classAt_ae)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S D : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-! ### The section as a plane -/

section Plane
variable (Φ : FaceChart T σ θ) (c : ℝ)

/-- The metrics `γ` of the sections `{v_σ(t,·,ω) = c}` in the planar labels. -/
def labelMetric (z : ℝ × R₂) : R₂ →L[ℝ] R₂ →L[ℝ] ℝ :=
  (Φ.metric (z.1,(c,z.2))).bilinearComp (ContinuousLinearMap.inr ℝ ℝ R₂)
    (ContinuousLinearMap.inr ℝ ℝ R₂)

theorem labelMetric_smooth : ContDiffOn ℝ ∞ (labelMetric Φ c) 𝓧 := by
  have hl : ContDiff ℝ ∞ fun z : ℝ × R₂ => ((z.1,(c,z.2)) : ℝ × FaceLabels) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hm : ContDiffOn ℝ ∞ (fun z : ℝ × R₂ => Φ.metric (z.1,(c,z.2))) 𝓧 :=
    Φ.metric_smooth.smooth.comp hl.contDiffOn fun z hz => ⟨hz.1,mem_univ _⟩
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  change ContDiffOn ℝ ∞ (fun z : ℝ × R₂ => Φ.metric (z.1,(c,z.2)) (0,v) (0,w)) 𝓧
  exact (hm.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- The metric of the slab on tangent vectors of the sections. -/
theorem metric_labels (z : ℝ × R₂) (u w : R₂) : T.slab.metric (Φ.face c z)
    (FaceSetting.lift Φ c z u) (FaceSetting.lift Φ c z w) = labelMetric Φ c z u w := by
  rw [metric_slice]
  change -(T.slab.n (Φ.face c z))^2 * 0 * 0 + T.slab.slice (Φ.face c z)
    (spatialDeriv Φ.X (z.1,(c,z.2)) (0,u)) (spatialDeriv Φ.X (z.1,(c,z.2)) (0,w)) = _
  rw [mul_zero,zero_add]
  rfl

variable (hD : 1 ≤ D) (h : Φ.Comparison D) {t : ℝ} (ht : t ∈ Icc 0 S)

/-- The physical section `{v_σ(t,·,ω) = c}` in the planar labels of a chart, at every time of the
closed interval. The comparison of the full metric gives `D⁻¹|Y|² ≤ γ(Y,Y) ≤ D|Y|²`. -/
def labelPlane : Comparable D where
  one_le := hD
  g y := labelMetric Φ c (t,y)
  smooth := contDiffOn_univ.mp ((labelMetric_smooth Φ c).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨ht,mem_univ _⟩)
  symm _ _ _ := Φ.metric_symm ht _ _ _
  bounds y v := by
    have hv := h t ht (c,y) (0,v)
    rw [zero_pow two_ne_zero,zero_add] at hv
    exact hv

/-- The area `dA_t` of the physical section is the metric measure of the plane, carried by the
chart. -/
theorem labelPlane_area : faceArea T σ θ c t =
    (labelPlane Φ c hD h ht).μ.map fun y => Φ.X (t,(c,y)) := by
  have hρ (y : R₂) : Φ.density (t,(c,y)) = (labelPlane Φ c hD h ht).ρ y := by
    refine congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => √A.det) (Matrix.ext fun i k => ?_)
    have hb (i : Fin 2) : EuclideanSpace.basisFun (Fin 2) ℝ i = Sobolev.axis i :=
      EuclideanSpace.basisFun_apply ..
    exact congrArg₂ (fun u w : R₂ => Φ.metric (t,(c,y)) (0,u) (0,w)) (hb i) (hb k)
  rw [Φ.section_area ht c]
  simp only [hρ]
  rfl

/-- The labels of a section identify the spaces `L^q(dA_t)` and `L^q(dμ_γ)`. -/
theorem labelPlane_eLpNorm {E : Type*} [NormedAddCommGroup E] (f : Space → E) (q : ℝ≥0∞) :
    eLpNorm f q (faceArea T σ θ c t) =
      eLpNorm (fun y => f (Φ.X (t,(c,y)))) q (labelPlane Φ c hD h ht).μ := by
  have hc : Continuous fun y : R₂ => Φ.X (t,(c,y)) :=
    (Φ.smooth.spatial ht).continuous.comp (Continuous.prodMk_right c)
  have hi : Function.Injective fun y : R₂ => Φ.X (t,(c,y)) := fun y y' he => by
    have h := congrArg (fun x => Φ.inverse (t,x)) he
    exact (Prod.ext_iff.mp (((Φ.slices.right t ht _).symm.trans h).trans
      (Φ.slices.right t ht _))).2
  rw [labelPlane_area Φ c hD h ht]
  exact (hc.measurableEmbedding hi).eLpNorm_map_measure

/-- The projection of the spacetime connection to the screen is the Levi-Civita connection of the
section metric, on fields with constant components in the labels. -/
theorem labelPlane_connection (y v u w : R₂) :
    T.slab.metric (Φ.face c (t,y)) (Along.cov 𝓧 (Φ.face c) (slabConn T) (0,v)
      (fun z => FaceSetting.lift Φ c z u) (t,y)) (FaceSetting.lift Φ c (t,y) w) =
        (labelPlane Φ c hD h ht).g y
          (Curvature.Chart.christoffel (labelPlane Φ c hD h ht).g y v u) w := by
  have hz : (t,y) ∈ 𝓧 := ⟨ht,mem_univ _⟩
  have hA := face_along Φ c hz
  let P := labelPlane Φ c hD h ht
  let b (v u w : R₂) := T.slab.metric (Φ.face c (t,y)) (Along.cov 𝓧 (Φ.face c) (slabConn T) (0,v)
    (fun z => FaceSetting.lift Φ c z u) (t,y)) (FaceSetting.lift Φ c (t,y) w)
  have hs (v u : R₂) : Along.cov 𝓧 (Φ.face c) (slabConn T) (0,v)
      (fun z => FaceSetting.lift Φ c z u) (t,y) =
        Along.cov 𝓧 (Φ.face c) (slabConn T) (0,v) (Along.tangent 𝓧 (Φ.face c) (0,u)) (t,y) := by
    have he : EqOn (fun z => FaceSetting.lift Φ c z u) (Along.tangent 𝓧 (Φ.face c) (0,u)) 𝓧 :=
      fun z hz => (face_tangent_space Φ c hz u).symm
    rw [Along.cov,Along.cov,fderivWithin_congr he (he hz)]
    exact congrArg (_ + ·) (congrArg _ (he hz))
  have hb (v u w : R₂) : b v u w = b u v w := by
    have h := hA.torsion (0,v) (0,u)
    rw [← hs,← hs] at h
    exact congrArg (fun Y => T.slab.metric (Φ.face c (t,y)) Y (FaceSetting.lift Φ c (t,y) w)) h
  have hl (u : R₂) : DifferentiableWithinAt ℝ (fun z => FaceSetting.lift Φ c z u) 𝓧 (t,y) :=
    ((lift_smooth Φ c (t,y) hz).differentiableWithinAt (by simp)).clm_apply
      (differentiableWithinAt_const u)
  have hγ : DifferentiableWithinAt ℝ (labelMetric Φ c) 𝓧 (t,y) :=
    (labelMetric_smooth Φ c (t,y) hz).differentiableWithinAt (by simp)
  have hp (v u w : R₂) : fderiv ℝ P.g y v u w = b v u w + b v w u := by
    have h := hA.pairing (0,v) (hl u) (hl w)
    have he : EqOn (fun z => T.slab.metric (Φ.face c z) (FaceSetting.lift Φ c z u)
        (FaceSetting.lift Φ c z w)) (fun z => labelMetric Φ c z u w) 𝓧 :=
      fun z _ => metric_labels Φ c z u w
    rw [fderivWithin_congr he (he hz)] at h
    have h₁ := Optical.MassiveShear.Face.fderiv_section (H := R₂ →L[ℝ] R₂ →L[ℝ] ℝ) (S := S)
      ht hγ v
    have h₂ : fderivWithin ℝ (fun z => labelMetric Φ c z u w) 𝓧 (t,y) (0,v) =
        fderivWithin ℝ (labelMetric Φ c) 𝓧 (t,y) (0,v) u w := by
      have h := ((hγ.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const u _ _)).clm_apply
        (hasFDerivWithinAt_const w _ _)).fderivWithin (hA.src _ hz)
      rw [h]
      simp
    rw [h₂] at h
    refine (congrArg (fun A : R₂ →L[ℝ] R₂ →L[ℝ] ℝ => A u w) h₁.2).symm.trans (h.trans
      (congrArg (_ + ·) ?_))
    exact hA.symm _ _
  have hk := P.chart.christoffel_lower (mem_univ y) v u w
  change b v u w = P.g y (Curvature.Chart.christoffel P.g y v u) w
  rw [hk,hp,hp,hp]
  linarith [hb v u w,hb v w u,hb u w v]

/-- The closed scalar gradient form of a physical section on real functions. -/
abbrev scalarForm := Heat.PlaneScalar.scalar.realForm (labelPlane Φ c hD h ht)

/-- The closed form of the screen connection of a physical section on real covariant `r`-tensors,
with the components in the frame `γ^{-1/2}∂_y`. -/
abbrev screenForm (r : ℕ) :=
  ((Root.leaf (labelPlane Φ c hD h ht)).bundle r).realForm (labelPlane Φ c hD h ht)

end Plane

/-! ### The common blocks -/

section Blocks
variable {a : Extension.Classical.Choices} {A : Extension.Classical.Setup a} {p : Parameters A}
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The calculus of a closed form on real classes, in particular of `scalarForm` and `screenForm`
on every section, is continuous and contractive and contains the resolvent. With the common
profiles its blocks are `P_{-1} = Q_{-1}` and `P_l = Q_l-Q_{l-1}` for `l ≥ 0`. They sum to the
identity. -/
theorem BaseChoices.blocks (C : BaseChoices p) {F : ClosedForm E V} (B : F.Conjugation) :
    (Continuous B.op ∧ (∀ g, ‖B.op g‖ ≤ ‖g‖) ∧ B.op coord = B.resolvent) ∧
    C.profile.H B.op 0 = B.flow.Q C.profile.n (-1) ∧
    (∀ l : ℕ, C.profile.H B.op (l+1) =
      B.flow.Q C.profile.n l - B.flow.Q C.profile.n ((l:ℤ)-1)) ∧
    ∀ x, HasSum (fun j => C.profile.H B.op j x) x :=
  ⟨⟨B.op_continuous,B.norm_op_le,B.op_coord⟩,(C.profile.real_blocks B 0).1,
    fun l => (C.profile.real_blocks B l).2.1.trans (B.flow.P_eq C.profile.moments l),
    fun x => (C.profile.real_sum B x).1⟩

end Blocks

/-! ### Exceptional sections -/

section Classes
variable (T σ θ) {E : Type*} [NormedAddCommGroup E] (f : Event → E) (t c : ℝ)

/-- The class in `L²(dA_t)` of an input on the section `{v_σ(t,·,ω) = c}`, and the zero class on
an exceptional section. The area is that of the prescribed section, also at `t = 0`. -/
def sectionClass : Lp E 2 (faceArea T σ θ c t) :=
  classAt 2 (faceArea T σ θ c t) (fun s x => f (s,x)) t

variable {T σ θ f t c}

theorem sectionClass_ae (h : MemLp (fun x => f (t,x)) 2 (faceArea T σ θ c t)) :
    sectionClass T σ θ f t c =ᵐ[faceArea T σ θ c t] fun x => f (t,x) := classAt_ae h

theorem sectionClass_zero (h : ¬MemLp (fun x => f (t,x)) 2 (faceArea T σ θ c t)) :
    sectionClass T σ θ f t c = 0 := dif_neg h

end Classes

end Curvature.Aggregation.PrefixData
