import Curvature.Optical.MassiveShear.FaceEnergy
import Curvature.Optical.PlaneEnergy.Hodge.Leaf
import Curvature.Optical.PlaneEnergy.Slots
import Curvature.Strategy.Provisional.Frame.Branch
import Curvature.Strategy.Provisional.Ordinary.OrdinaryBounds

/-!
# Lengths and derivatives of screen fields in the graph labels

For Lemmas `st:fd152-2:frame` and `st:fd152-2:sharp`. A covariant screen field of the prefix is read
in the coordinate vectors `Z_i` of a graph face. In the parallel frame its components are those of
the face of the increasing phase, so the length of the field in the section metric is the physical
length, the section gradient is `∇_PF` with the derivative slot first, and the time connection is
`D_tF = n∇^P_LF`, that is `D_t = ∇^P_{nL}` as announced in `st:fd152-2:sharp-bounds`. No bound or
smallness of the prefix enters.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum nablaL nablaP)
open Optical
open Optical.AngularGeometry (one one_apply)
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PlaneEnergy (form form_basis)
open Parabolic (spatialDeriv)
open Sharp.Frame (basis Basis₂ SlabField)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

local notation "𝓧" => ClosedData.cylinder 0 S R₂

namespace FaceChart

variable {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ) (c : ℝ) {k : ℕ}

theorem label_contDiff : ContDiff ℝ ∞ fun z : ℝ × R₂ => ((z.1,(c,z.2)) : ℝ × FaceLabels) :=
  contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)

/-- The parametrization of a face is smooth up to the caps. -/
theorem face_contDiffOn : ContDiffOn ℝ ∞ (C.face c) 𝓧 :=
  contDiffOn_fst.prodMk (C.smooth.smooth.comp (label_contDiff c).contDiffOn
    fun _ hp => ⟨hp.1,mem_univ _⟩)

theorem tangent_smooth (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R₂ => C.tangent (z.1,(c,z.2)) i) 𝓧 := by
  have hd : ContDiffOn ℝ ∞ (spatialDeriv C.X) (Icc 0 S ×ˢ univ) :=
    fun z hz => ((C.smooth z hz).spatial).regular hz
  exact contDiffOn_const.prodMk ((hd.comp (label_contDiff c).contDiffOn
    fun _ hp => ⟨hp.1,mem_univ _⟩).clm_apply contDiffOn_const)

theorem field_smooth {F : SlotField k} (hF : (T.phase σ).ScreenTensor θ F) :
    ContDiffOn ℝ ∞ F (Slab.side (Icc 0 S) Space) := by
  have h := hF.smooth (chartAt Space (0 : Space)) (chart_mem_maximalAtlas 0)
  rw [MassiveShear.repT_space] at h
  exact h.mono fun p hp => ⟨hp,mem_univ _,mem_univ _⟩

/-- A smooth screen field is smooth in the labels, the caps included. -/
theorem planeField_smooth {F : SlotField k} (hF : (T.phase σ).ScreenTensor θ F) :
    Sharp.Frame.Smooth S (C.planeField c F) := by
  intro I J
  have h₁ : ContDiffOn ℝ ∞ (fun z => F (C.face c z)) 𝓧 :=
    (field_smooth hF).comp (C.face_contDiffOn c) fun _ hz => ⟨hz.1,mem_univ _⟩
  let E := (ContinuousLinearMap.id ℝ ((ℝ × Space) [×k]→L[ℝ] ℝ)).continuousMultilinearMapOption
  have hE : ContDiff ℝ ∞ (fun w : ((ℝ × Space) [×k]→L[ℝ] ℝ) × (Fin k → ℝ × Space) =>
      E fun _ => w) :=
    E.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact (hE.comp_contDiffOn (h₁.prodMk (contDiffOn_pi.mpr fun i => C.tangent_smooth c (J i)))).congr
    fun z _ => C.planeField_components c F z I J

end FaceChart

/-- The values of the form on the words of any basis are the components in this basis. -/
theorem form_components {k : ℕ} (e : Basis₂) (U : Tensor R₂ 0 k) (I : Fin 0 → Fin 2)
    (w : Fin k → Fin 2) : form U (e ∘ w) = Tensor.components e 0 k U (I,w) := by
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply]
  rfl

/-- The time connection at a point depends on the connection at this point only. -/
theorem Dt_congr {k : ℕ} {A A' : ℝ × R₂ → R₂ →L[ℝ] R₂} {z : ℝ × R₂} (h : A z = A' z)
    (F : SlabField 0 k) :
    SectionCurl.Dt (Icc 0 S) A F z = SectionCurl.Dt (Icc 0 S) A' F z := by
  simp only [SectionCurl.Dt,h]

private theorem derivative_congr {k : ℕ} {g g' : BilinearField 𝓘(ℝ,R₂) R₂}
    (hg : IsRiemannian 𝓘(ℝ,R₂) g) (hg' : IsRiemannian 𝓘(ℝ,R₂) g') (h : g = g')
    (F : R₂ → Tensor R₂ 0 k) (y : R₂) :
    (Tensor.covariantDerivative basis hg.toSmoothMetric (fun y => F y) y : Tensor R₂ 0 (k+1)) =
      Tensor.covariantDerivative basis hg'.toSmoothMetric (fun y => F y) y := by
  subst h
  rfl

namespace PrefixLabels

variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) {k : ℕ}
  {z : ℝ × R₂}

/-- The components of a field in the parallel frame are those of the face of the phase. -/
theorem form_frame (F : SlotField k) (hz : z ∈ 𝓧) (w : Fin k → Fin 2) :
    form ((L.graphChart σ θ).planeField c F z) ((L.setting H σ θ c).e z.1 z.2 ∘ w) =
      (L.graphFace H σ θ c).comp F z w := by
  rw [FaceChart.form_planeField]
  exact congrArg (F _) (funext fun i => (L.graphFace_vector H σ θ c hz (w i)).symm)

section Chart

variable {Λ' : ℝ} (K : BroadFace.Chart S Λ' Space Space)

/-- The length of a field in the section metric is the physical length on the face. -/
theorem length_chart (hK : ∀ z ∈ 𝓧, K.γ z = (L.setting H σ θ c).γ z) (F : SlotField k)
    (hz : z ∈ 𝓧) : K.length ((L.graphChart σ θ).planeField c F) z =
      fieldLength T σ θ F ((L.graphChart σ θ).face c z) := by
  refine Eq.trans ?_ ((L.graphFace H σ θ c).norm_comp hz F)
  have he (i j) : (K.P z.1).riemannian.flat z.2 ((L.setting H σ θ c).e z.1 z.2 i)
      ((L.setting H σ θ c).e z.1 z.2 j) = if i = j then 1 else 0 := by
    refine Eq.trans ?_ ((L.setting H σ θ c).parallel.ortho z.1 hz.1 z.2 i j)
    refine Eq.trans ?_ (congrArg (fun B : R₂ →L[ℝ] R₂ →L[ℝ] ℝ =>
      B ((L.setting H σ θ c).e z.1 z.2 i) ((L.setting H σ θ c).e z.1 z.2 j))
        ((K.P_g hz.1 z.2).trans (hK z hz)))
    rfl
  rw [BroadFace.Chart.length,Tensor.metricNorm_ortho he,EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun w _ => congrArg (‖·‖^2) ?_)
  exact (form_components _ _ Fin.elim0 w).symm.trans (L.form_frame H σ θ c F hz w)

/-- The time connection on the graph face is `D_t = ∇^P_{nL}`. -/
theorem time_setting {F : SlotField k} (hF : (T.phase σ).ScreenTensor θ F) (hz : z ∈ 𝓧) :
    SectionCurl.Dt (Icc 0 S) (L.setting H σ θ c).A ((L.graphChart σ θ).planeField c F) z =
      T.slab.n ((L.graphChart σ θ).face c z) •
        (L.graphChart σ θ).planeField c (nablaL (T.phase σ) θ F) z := by
  refine form_ext ((L.setting H σ θ c).e z.1 z.2) fun w => ?_
  have hm := PlaneEnergy.moving_rule T.pos 1 (L.setting H σ θ c).A
    ((L.graphChart σ θ).planeField_smooth c hF) hz
    (Y := fun i z => (L.setting H σ θ c).e z.1 z.2 (w i))
    fun i => (L.setting H σ θ c).parallel.smooth (w i)
  have hd (i : Fin k) : (1:ℝ)⁻¹ • (derivWithin (fun t => (L.setting H σ θ c).e t z.2 (w i))
      (Icc 0 S) z.1 + (L.setting H σ θ c).A z ((L.setting H σ θ c).e z.1 z.2 (w i))) = 0 := by
    rw [((L.setting H σ θ c).parallel.derivative z.1 hz.1 z.2 (w i)).derivWithin
      (uniqueDiffOn_Icc T.pos _ hz.1)]
    exact (congrArg _ (neg_add_cancel _)).trans (smul_zero _)
  have hs : ∑ i, form ((L.graphChart σ θ).planeField c F z)
      (update (fun j => (L.setting H σ θ c).e z.1 z.2 (w j)) i ((1:ℝ)⁻¹ •
        (derivWithin (fun t => (L.setting H σ θ c).e t z.2 (w i)) (Icc 0 S) z.1 +
          (L.setting H σ θ c).A z ((L.setting H σ θ c).e z.1 z.2 (w i))))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hd i]
      exact (form _).map_coord_zero i (update_self _ _ _)
  have hu : DifferentiableWithinAt ℝ (fun y => (L.graphFace H σ θ c).comp F y w) 𝓧 z :=
    ((L.graphFace H σ θ c).comp_smooth hz hF w).differentiableWithinAt (by simp)
  have ht : derivWithin (fun t => form ((L.graphChart σ θ).planeField c F (t,z.2))
      (fun i => (L.setting H σ θ c).e t z.2 (w i))) (Icc 0 S) z.1 =
      T.slab.n ((L.graphChart σ θ).face c z) *
        (L.graphFace H σ θ c).comp (nablaL (T.phase σ) θ F) z w := by
    have hc : ∀ t ∈ Icc 0 S, form ((L.graphChart σ θ).planeField c F (t,z.2))
        (fun i => (L.setting H σ θ c).e t z.2 (w i)) = (L.graphFace H σ θ c).comp F (t,z.2) w :=
      fun t ht => L.form_frame H σ θ c F (z := (t,z.2)) ⟨ht,mem_univ _⟩ w
    rw [derivWithin_congr hc (hc z.1 hz.1),
      (ClosedData.time_derivative hu).derivWithin (uniqueDiffOn_Icc T.pos _ hz.1)]
    exact (L.graphFace H σ θ c).comp_time hF hz w
  rw [hs,ht,sub_zero,inv_one,one_smul,one_mul] at hm
  refine hm.trans ?_
  rw [PlaneEnergy.form_smul,L.form_frame H σ θ c _ hz]

/-- The section gradient of a field in the labels is `∇_PF`, with the derivative slot first. -/
theorem gradient_chart (hK : ∀ z ∈ 𝓧, K.γ z = (L.setting H σ θ c).γ z) {F : SlotField k}
    (hF : (T.phase σ).ScreenTensor θ F) (hz : z ∈ 𝓧) :
    K.gradient ((L.graphChart σ θ).planeField c F) z =
      (L.graphChart σ θ).planeField c (nablaP (T.phase σ) θ F) z := by
  obtain ⟨t,y⟩ := z
  have ht : t ∈ Icc 0 S := hz.1
  let 𝓕 := L.graphFace H σ θ c
  let Y : R₂ → Tensor R₂ 0 k := fun y => (L.graphChart σ θ).planeField c F (t,y)
  have hg : (K.P t).g = fun y => 𝓕.setting.γ (t,y) :=
    funext fun y => (K.P_g ht y).trans (hK (t,y) ⟨ht,mem_univ _⟩)
  refine (derivative_congr (K.P t).riemannian (𝓕.setting.γ_metric ht) hg Y y).trans ?_
  have hY : Tensor.RegularOn basis ∞ (E := R₂) (M := R₂) (fun y => Y y) univ :=
    PlaneHodge.regular_univ (((L.graphChart σ θ).planeField_smooth c hF).slice ht)
  have he : 𝓕.setting.encode t (fun y => Y y) = fun y => 𝓕.comp F (t,y) := by
    funext y
    refine PiLp.ext fun w => ?_
    refine (𝓕.setting.encode_eq t (fun y => Y y) y w Fin.elim0).trans ?_
    exact (form_components _ _ Fin.elim0 w).symm.trans
      (L.form_frame H σ θ c F (z := (t,y)) ⟨ht,mem_univ _⟩ w)
  refine form_ext (𝓕.e t y) fun w => ?_
  have h₁ := 𝓕.setting.gradient_components ht hY y (w 0) (Fin.tail w)
  rw [he] at h₁
  have h₂ : Fin.cons (𝓕.e t y (w 0)) (𝓕.e t y ∘ Fin.tail w) = 𝓕.e t y ∘ w := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  have h₃ := (congrArg (fun a : Hodge.Gradient ℝ k => a (w 0) (Fin.tail w))
    (Massive.FaceTraces.Inputs.grad_eq 𝓕.setting (𝓕.comp F) ht y)).symm.trans
      (𝓕.comp_row hF hz (w 0) (Fin.tail w))
  refine (congrArg (form _) h₂.symm).trans ?_
  refine (Tensor.covariant_apply _ Fin.elim0 _).trans (h₁.symm.trans (h₃.trans ?_))
  refine Eq.trans ?_ (L.form_frame H σ θ c (nablaP (T.phase σ) θ F) (z := (t,y)) hz w).symm
  rw [MassiveShear.Face.comp_apply,nablaP_eq,AngularGeometry.PositivePhase.nabla_apply]
  have hS := 𝓕.screenPair hz
  exact congrArg (fun u => (T.phase σ).DP θ F _ u fun i => 𝓕.E (t,y) (Fin.tail w i))
    (hS.fix hz.1 (mem_univ θ) (w 0)).symm

end Chart

end PrefixLabels
end Curvature.Strategy.Provisional
