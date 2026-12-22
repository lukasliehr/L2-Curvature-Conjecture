import Curvature.Dispersive.Phase.Basic

/-!
# Angular derivatives of the spacetime differential

For Lemma `st:dispersive:null` (b). Near a point and an angle the phase has one
smooth open representative on the product of the two coordinate spaces. This gives
smoothness in the angle of the spacetime differential at a fixed point, smoothness
on the slab of the angular derivatives and the exchange of the two derivatives, up to
the boundary.
-/

open Filter Set Module Manifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Dispersive

open Angular (Sphere Space planeAt)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {u : M × Sphere → ℝ}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- An open representative of a function on the product with the sphere. -/
structure Rep (I : ModelWithCorners ℝ E H) (u : M × Sphere → ℝ) (a p : M) (θ : Sphere)
    (F : E × Plane → ℝ) (D : Set (E × Plane)) : Prop where
  source : p ∈ (extChartAt I a).source
  isOpen : IsOpen D
  mem : (extChartAt I a p,extChartAt (𝓡 2) θ θ) ∈ D
  smooth : ContDiffOn ℝ ∞ F D
  agrees : ∀ q ∈ (extChartAt I a).source, ∀ ν ∈ (extChartAt (𝓡 2) θ).source,
    (extChartAt I a q,extChartAt (𝓡 2) θ ν) ∈ D →
      F (extChartAt I a q,extChartAt (𝓡 2) θ ν) = u (q,ν)

theorem exists_rep (hu : SmoothScalar (I.prod (𝓡 2)) u) {a p : M}
    (hp : p ∈ (extChartAt I a).source) (θ : Sphere) : ∃ F D, Rep I u a p θ F D := by
  obtain ⟨F,D,H⟩ := hu (p,θ) (a,θ)
    (by rw [extChartAt_prod]; exact ⟨hp,mem_extChartAt_source θ⟩)
  have hm := H.mem
  rw [extChartAt_prod] at hm
  refine ⟨F,D,hp,H.isOpen,hm,H.smooth,fun q hq ν hν hz => ?_⟩
  have he := H.agrees (q,ν)
  rw [extChartAt_prod] at he
  exact he ⟨hq,hν⟩ hz

/-- The coordinate velocity of the curve through θ. -/
def velocity (θ : Sphere) (v : planeAt θ) : Plane :=
  deriv (fun s => extChartAt (𝓡 2) θ (line θ v s)) 0

theorem velocity_deriv (θ : Sphere) (v : planeAt θ) :
    HasDerivAt (fun s => extChartAt (𝓡 2) θ (line θ v s)) (velocity θ v) 0 := by
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,Plane) ∞ (extChartAt (𝓡 2) θ) (line θ v 0) := by
    rw [line_zero]
    exact contMDiffAt_extChartAt
  exact ((hc.comp (0:ℝ) (line_smooth θ v)).contDiffAt.differentiableAt (by simp)).hasDerivAt

namespace Rep

variable {a p : M} {θ : Sphere} {F : E × Plane → ℝ} {D : Set (E × Plane)}
    (R : Rep I u a p θ F D)
include R

theorem at_angle {ν : Sphere} (hν : ν ∈ (extChartAt (𝓡 2) θ).source)
    (hm : (extChartAt I a p,extChartAt (𝓡 2) θ ν) ∈ D) :
    ScalarRepresentative I (fun q => u (q,ν)) a p
      (fun y => F (y,extChartAt (𝓡 2) θ ν))
      ((fun y => (y,extChartAt (𝓡 2) θ ν)) ⁻¹' D) := by
  have hc : ContDiff ℝ ∞ (fun y : E => (y,extChartAt (𝓡 2) θ ν)) :=
    contDiff_id.prodMk contDiff_const
  exact ⟨R.isOpen.preimage hc.continuous,hm,
    R.smooth.comp hc.contDiffOn (mapsTo_preimage _ _),fun q hq hz => R.agrees q hq ν hν hz⟩

theorem near : ∀ᶠ ν in 𝓝 θ, ν ∈ (extChartAt (𝓡 2) θ).source ∧
    (extChartAt I a p,extChartAt (𝓡 2) θ ν) ∈ D := by
  have hc : ContinuousAt (fun ν => (extChartAt I a p,extChartAt (𝓡 2) θ ν)) θ :=
    continuousAt_const.prodMk (continuousAt_extChartAt (I := 𝓡 2) θ)
  exact Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓡 2) θ)
    (hc.preimage_mem_nhds (R.isOpen.mem_nhds R.mem))

theorem angle_smooth : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => u (p,ν)) θ := by
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,E × Plane) ∞
      (fun ν => (extChartAt I a p,extChartAt (𝓡 2) θ ν)) θ :=
    contMDiffAt_const.prodMk_space contMDiffAt_extChartAt
  have hF := (R.smooth.contDiffAt (R.isOpen.mem_nhds R.mem)).contMDiffAt
  exact (hF.comp θ hc).congr_of_eventuallyEq
    (R.near.mono fun ν hν => (R.agrees p R.source ν hν.1 hν.2).symm)

/-- The angular derivative has a smooth representative on the slab. -/
theorem label (v : planeAt θ) :
    ScalarRepresentative I (fun q => angularD (fun ν => u (q,ν)) θ v) a p
      (fun y => fderiv ℝ F (y,extChartAt (𝓡 2) θ θ) (0,velocity θ v))
      ((fun y => (y,extChartAt (𝓡 2) θ θ)) ⁻¹' D) := by
  have hc : ContDiff ℝ ∞ (fun y : E => (y,extChartAt (𝓡 2) θ θ)) :=
    contDiff_id.prodMk contDiff_const
  refine ⟨R.isOpen.preimage hc.continuous,R.mem,?_,fun q hq hz => ?_⟩
  · exact (((R.smooth.fderiv_of_isOpen R.isOpen (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp
      hc.contDiffOn (mapsTo_preimage _ _))).clm_apply contDiffOn_const
  · have Q : Rep I u a q θ F D := ⟨hq,R.isOpen,hz,R.smooth,R.agrees⟩
    symm
    refine angularD_of_line (Q.angle_smooth.mdifferentiableAt (by simp)) ?_
    have hd : HasFDerivAt F (fderiv ℝ F (extChartAt I a q,extChartAt (𝓡 2) θ θ))
        (extChartAt I a q,extChartAt (𝓡 2) θ (line θ v 0)) := by
      rw [line_zero]
      exact ((R.smooth.contDiffAt (R.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    refine (hd.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) _).prodMk (velocity_deriv θ v))).congr_of_eventuallyEq ?_
    have hl := line_continuous θ v
    rw [ContinuousAt,line_zero] at hl
    exact (hl.eventually Q.near).mono fun s hs => (Q.agrees q hq _ hs.1 hs.2).symm

variable [IsManifold I 1 M]

/-- The spacetime differential at p depends smoothly on the angle. -/
theorem differential_smooth :
    ContMDiffAt (M' := E →L[ℝ] ℝ) (𝓡 2) 𝓘(ℝ,E →L[ℝ] ℝ) ∞
      (fun ν => mvfderiv I (fun q => u (q,ν)) p) θ := by
  let x := extChartAt I a p
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) (x,extChartAt (𝓡 2) θ θ) :=
    (R.smooth.contDiffAt (R.isOpen.mem_nhds R.mem)).fderiv_right (by simp)
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,E × Plane) ∞ (fun ν => (x,extChartAt (𝓡 2) θ ν)) θ :=
    contMDiffAt_const.prodMk_space contMDiffAt_extChartAt
  let B : ((E × Plane) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × Plane) ℝ).flip ((ContinuousLinearMap.inl ℝ E Plane).comp
      (chartD I a p))
  have hB := (B.contDiff (n := ∞)).contMDiff.contMDiffAt.comp θ (hd.contMDiffAt.comp θ hc)
  refine hB.congr_of_eventuallyEq (R.near.mono fun ν hν => ?_)
  refine ((R.at_angle hν.1 hν.2).deriv R.source hν.2).trans ?_
  have hF := (R.smooth.contDiffAt (R.isOpen.mem_nhds hν.2)).differentiableAt (by simp)
  have he : fderiv ℝ (fun y => F (y,extChartAt (𝓡 2) θ ν)) x =
      (fderiv ℝ F (x,extChartAt (𝓡 2) θ ν)).comp (.inl ℝ E Plane) :=
    (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x (extChartAt (𝓡 2) θ ν))).fderiv
  exact congrArg (fun A : E →L[ℝ] ℝ => A.comp (chartD I a p)) he

/-- The angular and spacetime derivatives commute. -/
theorem mixed (v : planeAt θ) :
    HasDerivAt (F := E →L[ℝ] ℝ) (fun s => mvfderiv I (fun q => u (q,line θ v s)) p)
      (mvfderiv I (fun q => angularD (fun ν => u (q,ν)) θ v) p) 0 := by
  let x := extChartAt I a p
  let K : E × ℝ → ℝ := fun z => F (z.1,extChartAt (𝓡 2) θ (line θ v z.2))
  have hF := R.smooth.contDiffAt (R.isOpen.mem_nhds R.mem)
  have hl : ContDiffAt ℝ ∞ (fun s => extChartAt (𝓡 2) θ (line θ v s)) 0 := by
    have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,Plane) ∞ (extChartAt (𝓡 2) θ) (line θ v 0) := by
      rw [line_zero]
      exact contMDiffAt_extChartAt
    exact (hc.comp (0:ℝ) (line_smooth θ v)).contDiffAt
  have hK : ContDiffAt ℝ 2 K (x,0) := by
    have hF' : ContDiffAt ℝ ∞ F (x,extChartAt (𝓡 2) θ (line θ v (x,(0:ℝ)).2)) := by
      rw [line_zero]
      exact hF
    have hc : ContDiffAt ℝ ∞ (fun z : E × ℝ => (z.1,extChartAt (𝓡 2) θ (line θ v z.2)))
        (x,(0:ℝ)) :=
      contDiffAt_fst.prodMk (ContDiffAt.comp (g := fun s => extChartAt (𝓡 2) θ (line θ v s))
        (x,(0:ℝ)) hl contDiffAt_snd)
    exact (hF'.comp (x,(0:ℝ)) hc).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have H := mixed_param hK
  have hc := line_continuous θ v
  rw [ContinuousAt,line_zero] at hc
  have h₁ : ∀ᶠ s in 𝓝 (0:ℝ), mvfderiv I (fun q => u (q,line θ v s)) p =
      (fderiv ℝ (fun y => K (y,s)) x).comp (chartD I a p) :=
    (hc.eventually R.near).mono fun s hs => (R.at_angle hs.1 hs.2).deriv R.source hs.2
  have h₂ : (fun y => fderiv ℝ F (y,extChartAt (𝓡 2) θ θ) (0,velocity θ v)) =ᶠ[𝓝 x]
      fun y => deriv (fun s => K (y,s)) 0 := by
    have hc : ContinuousAt (fun y : E => (y,extChartAt (𝓡 2) θ θ)) x := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (R.isOpen.mem_nhds R.mem)] with y hy
    have hd : HasFDerivAt F (fderiv ℝ F (y,extChartAt (𝓡 2) θ θ))
        (y,extChartAt (𝓡 2) θ (line θ v 0)) := by
      rw [line_zero]
      exact ((R.smooth.contDiffAt (R.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) y).prodMk (velocity_deriv θ v))).deriv.symm
  have h₃ : mvfderiv I (fun q => angularD (fun ν => u (q,ν)) θ v) p =
      (fderiv ℝ (fun y => deriv (fun s => K (y,s)) 0) x).comp (chartD I a p) := by
    rw [(R.label v).deriv R.source R.mem,h₂.fderiv_eq]
  let B : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip (chartD I a p)
  have hB := B.hasFDerivAt.comp_hasDerivAt (0:ℝ) H
  exact (hB.congr_of_eventuallyEq h₁).congr_deriv h₃.symm

end Rep

end Curvature.Dispersive
