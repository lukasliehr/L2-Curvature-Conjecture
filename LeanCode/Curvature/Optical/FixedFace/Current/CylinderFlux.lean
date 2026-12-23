import Curvature.Optical.Cylinder.Graph
import Curvature.Optical.FixedFace.Bridge
import Curvature.Optical.FixedFace.Current.Adapted
import Curvature.Optical.FixedFace.Current.LeafFlux
import Curvature.Optical.FixedFace.Data

/-!
# The cap flux of the current on the face

Lemma `st:fd109-1:cutoff-flux`. For F dual to the second fundamental form k on the slice bundle and
the face isometry I, the current `J_F(L)` only uses derivatives of k along the screen. It is the
leaf current in the direction of the normal V, so the flux bound on the half leaf applies to the
cut-off form `q(y/R)k` at every time, the caps included.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η}

namespace Charts

variable (C : Charts B K) (v : ℝ) {s : ℝ} {z : Base} (hs : s ∈ Ioc 0 S)

local notation "𝓐" => C.cylinder v hs
local notation "𝓢" => setting B
local notation "D" => domain s

/-- The derivative of k at a point of the face, for all directions and slots of the manifold. -/
private def slots (q : Carrier B) :
    TangentSpace A q →ₗ[ℝ] TangentSpace A q →ₗ[ℝ] TangentSpace A q →ₗ[ℝ] ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ((slotMap B B.kk i j (incl q)).comp (dι q).toLinearMap).smulRight
    ((metric B q ((𝓢).e i.succ q)).toLinearMap.smulRight
      (metric B q ((𝓢).e j.succ q)).toLinearMap)

private theorem slots_apply (q : Carrier B) (W Y Z : TangentSpace A q) : slots q W Y Z =
    ∑ i : Fin 3, ∑ j : Fin 3, slotEntry B B.kk i j (incl q) (dι q W) *
      (metric B q ((𝓢).e i.succ q) Y * metric B q ((𝓢).e j.succ q) Z) := by
  simp only [slots,LinearMap.sum_apply]
  rfl

private theorem gram_spatial (q : Carrier B) (i j : Fin 3) :
    metric B q ((𝓢).e i.succ q) ((𝓢).e j.succ q) = if i = j then 1 else 0 := by
  rw [(𝓢).gram q,Connection.sign_succ]
  simp only [Fin.succ_inj]

/-- The pairing of a frame vector with the normal of the level in its leaf. -/
theorem frame_normal (hz : z ∈ D) (i : Fin 3) :
    metric B (C.face v z) ((𝓢).e i.succ (C.face v z)) ((𝓐).spatialFrame 0 z) =
      B.g (C.faceIn v z) (B.e i.succ (C.faceIn v z)).2 (V B C.U (C.faceIn v z)) := by
  have hN : dι (C.face v z) ((𝓐).spatialFrame 0 z) = (0,V B C.U (incl (C.face v z))) := by
    rw [Cylinder.Data.spatialFrame,Cylinder.Data.frame]
    exact ((congrArg (dι _) ((𝓐).identify_generator z)).trans (C.N_cylinder _))
  rw [metric_apply,hN,dι_e,B.e_succ (mem_slab _) i,slice_metric,C.incl_face v (times_mem hs hz)]

/-- The current of k in the direction of the generator is the leaf current in the direction V. -/
theorem current_generator (hz : z ∈ D) :
    (𝓐).current (𝓐).kForm z ((𝓐).frame z 0) = C.normalCurrent (C.faceIn v z) := by
  have hp := C.incl_face v (times_mem hs hz)
  have he (i : Fin 3) : dι (C.face v z) ((𝓢).e i.succ (C.face v z)) =
      B.e i.succ (C.faceIn v z) := by rw [dι_e,hp]
  have hk (i j : Fin 3) := C.kForm_adapted v hs hz i j
  have hd (l i j : Fin 3) : slotEntry B B.kk i j (incl (C.face v z))
      (dι (C.face v z) ((𝓢).e l.succ (C.face v z))) = B.dkk l i j (C.faceIn v z) := by
    rw [he,hp]
    exact slotEntry_frame B (C.faceIn_maps v hs hz) l i j
  have hN := (𝓢).spatial_expand (C.face v z) ((𝓐).spatialFrame_spatial 0 z hz)
  have hG (G : TangentSpace A (C.face v z) →L[ℝ] TangentSpace A (C.face v z) →L[ℝ] ℝ)
      (c : Fin 3 → ℝ) (W : TangentSpace A (C.face v z)) :
      G (∑ i : Fin 3, c i • (𝓢).e i.succ (C.face v z)) W =
        ∑ i : Fin 3, c i * G ((𝓢).e i.succ (C.face v z)) W := by
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  refine (Cylinder.Data.current_normal (𝓢) hz (𝓐).kForm (slots (C.face v z))
    fun i Y Z hY hZ => ?_).trans ?_
  · let L : TangentSpace A (C.face v z) →ₗ[ℝ] TangentSpace A (C.face v z) →ₗ[ℝ] ℝ :=
      ((𝓐).nablaForm (𝓐).kForm z ((𝓐).frame z i.succ)).toLinearMap₁₂
    refine ((𝓢).bilinear_expand (C.face v z) L hY hZ).trans (Eq.trans ?_
      (slots_apply (C.face v z) _ _ _).symm)
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h := C.nablaForm_adapted v hs hz ((𝓐).frame z i.succ) a b
    rw [← C.push_face v hs hz,(𝓐).push_frame_succ,← hp] at h
    exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) ((𝓢).metric.symm _ Y _)
      ((𝓢).metric.symm _ Z _)) h).trans (mul_comm _ _)
  · have hs₁ (j a : Fin 3) : slots (C.face v z) ((𝓢).e j.succ (C.face v z))
        ((𝓐).spatialFrame 0 z) ((𝓢).e a.succ (C.face v z)) =
        ∑ i : Fin 3, B.dkk j i a (C.faceIn v z) *
          B.g (C.faceIn v z) (B.e i.succ (C.faceIn v z)).2 (V B C.U (C.faceIn v z)) := by
      rw [slots_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [gram_spatial,hd,C.frame_normal v hs hz,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have hs₂ (j a : Fin 3) : slots (C.face v z) ((𝓢).e j.succ (C.face v z))
        ((𝓢).e j.succ (C.face v z)) ((𝓢).e a.succ (C.face v z)) =
        B.dkk j j a (C.faceIn v z) := by
      rw [slots_apply]
      simp only [gram_spatial,hd,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
        if_true]
    have hs₃ (a : Fin 3) : (𝓐).kForm z ((𝓐).spatialFrame 0 z) ((𝓢).e a.succ (C.face v z)) =
        ∑ i : Fin 3, B.g (C.faceIn v z) (B.e i.succ (C.faceIn v z)).2
          (V B C.U (C.faceIn v z)) * B.kk i a (C.faceIn v z) := by
      refine (congrArg (fun W => (𝓐).kForm z W ((𝓢).e a.succ (C.face v z))) hN).trans ?_
      refine (hG ((𝓐).kForm z) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      exact congrArg₂ (· * ·) (((𝓢).metric.symm _ _ _).trans (C.frame_normal v hs hz i)) (hk i a)
    have hT (j a : Fin 3) : (𝓐).kForm z ((𝓢).e j.succ ((𝓐).Φ z)) ((𝓢).e a.succ ((𝓐).Φ z)) *
          slots (C.face v z) ((𝓢).e j.succ ((𝓐).Φ z)) ((𝓐).spatialFrame 0 z)
            ((𝓢).e a.succ ((𝓐).Φ z)) -
        (𝓐).kForm z ((𝓐).spatialFrame 0 z) ((𝓢).e a.succ ((𝓐).Φ z)) *
          slots (C.face v z) ((𝓢).e j.succ ((𝓐).Φ z)) ((𝓢).e j.succ ((𝓐).Φ z))
            ((𝓢).e a.succ ((𝓐).Φ z)) =
        ∑ i : Fin 3, (B.kk j a (C.faceIn v z) * B.dkk j i a (C.faceIn v z) -
          B.kk i a (C.faceIn v z) * B.dkk j j a (C.faceIn v z)) *
            B.g (C.faceIn v z) (B.e i.succ (C.faceIn v z)).2 (V B C.U (C.faceIn v z)) := by
      refine (congrArg₂ (· - ·) (congrArg₂ (· * ·) (hk j a) (hs₁ j a))
        (congrArg₂ (· * ·) (hs₃ a) (hs₂ j a))).trans ?_
      simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => hT j a).trans ?_
    simp only [normalCurrent,leafCurrent,Finset.sum_mul]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm

end Charts

/-- **Lemma** `st:fd109-1:cutoff-flux`. The constant is chosen after K, Λ and the cutoff q, before
the slab, the data, the face, `R ≥ 1` and the time. `F.cylinder.kForm` is the form dual to F on the
slice bundle and `current` the current of `st:ordinary:current` with the face isometry. -/
theorem cutoff_flux (K Λ : ℝ) (hK : 1 ≤ K) {q : X → ℝ} (Q : Cutoff q) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h) (R : ℝ),
      1 ≤ R → ∀ t ∈ Icc 0 s,
        Integrable (fun y => F.cylinder.current (fun z => q (R⁻¹ • z.2) • F.cylinder.kForm z) (t,y)
          (F.cylinder.generator (t,y))) (F.cylinder.area t) ∧
        |∫ y, F.cylinder.current (fun z => q (R⁻¹ • z.2) • F.cylinder.kForm z) (t,y)
          (F.cylinder.generator (t,y)) ∂F.cylinder.area t| ≤ c * η ^ 2 := by
  obtain ⟨c,hc,H⟩ := normal_flux K Λ hK Q
  refine ⟨c,hc,fun S η B C v s h F R hR t ht => ?_⟩
  have hz (y : X) : ((t,y) : Base) ∈ domain s := ⟨ht,mem_univ _⟩
  have hk : F.cylinder.SmoothForm F.cylinder.kForm := Cylinder.Data.kForm_smooth (setting B)
  have hm : ContDiff ℝ ∞ (fun z : Base => q (R⁻¹ • z.2)) :=
    Q.smooth.comp (contDiff_snd.const_smul _)
  have he (y : X) : F.cylinder.current (fun z => q (R⁻¹ • z.2) • F.cylinder.kForm z) (t,y)
      (F.cylinder.generator (t,y)) =
        q (R⁻¹ • y) ^ 2 * F.cylinder.current F.cylinder.kForm (t,y) (F.cylinder.frame (t,y) 0) :=
    hk.current_smul hm.contDiffOn (hz y) 0
  constructor
  · have hc₁ : Continuous fun y : X =>
        F.cylinder.current F.cylinder.kForm (t,y) (F.cylinder.frame (t,y) 0) :=
      (hk.current_smooth 0).continuousOn.comp_continuous (by fun_prop) hz
    have hc₂ : Continuous fun y : X => q (R⁻¹ • y) ^ 2 :=
      (Q.smooth.continuous.comp (continuous_const_smul _)).pow 2
    have hs : HasCompactSupport fun y : X => q (R⁻¹ • y) ^ 2 := by
      have h := Q.compact.comp_homeomorph
        (Homeomorph.smulOfNeZero (R⁻¹) (inv_ne_zero (zero_lt_one.trans_le hR).ne') : X ≃ₜ X)
      exact h.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
    haveI := F.cylinder.area_finite ht
    simp only [he]
    exact (hc₂.mul hc₁).integrable_of_hasCompactSupport hs.mul_right
  · simp only [he,C.current_generator v F.time (hz _)]
    rw [← C.plane_area v F.time ht]
    exact H S η B C v s F.time R hR t ht

end Curvature.Optical.FixedFace
