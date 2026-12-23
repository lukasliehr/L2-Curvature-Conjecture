import Curvature.Optical.Estimates.Dominated
import Curvature.Strategy.Provisional.Ordinary.GraphPaths
import Curvature.Strategy.Provisional.Tails.Norms

/-!
# Curvature paths on the faces

For `st:a28-optical-prefix:tails`. The components of an exterior field in the coordinate vectors of
a transported chart are jointly continuous in time and label. Their Euclidean length is at most a
fixed multiple of the profile at the radius of the label, for all times. The profile is square
integrable over the plane, so dominated convergence gives continuity in time into `L²(dy)`, up to
both caps.
-/

open Filter Finset MeasureTheory Set Manifold
open scoped ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.Tails

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical (dominated_l2)
open Optical.AngularGeometry (frameLength)
open Optical.Bootstrap (ClassicalPath)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (join)
open Optical.PhaseSlab (joint_continuousOn vsize vsize_slice)
open Parabolic (spatialDeriv)
open ScreenJets (apply_le array_le)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "axes" => Dispersive.Rays.axis

variable {S Λ D K : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {t : ℝ} {N : ℕ} {u : ℕ → ℝ}

/-- The value on slice vectors in terms of the Cartesian entries. -/
theorem slice_value {k : ℕ} (F : (ℝ × Space) [×k]→L[ℝ] ℝ) (z : Fin k → Space) :
    F (fun i => (0,z i)) = ∑ I : Fin k → Fin 3, (∏ i, z i (I i)) * F (axes ∘ I) := by
  have h (v : Space) : ((0:ℝ),v) = ∑ j, v j • axes j := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      change (0:ℝ) = ∑ j, v j • (0:ℝ)
      simp
    · rw [Prod.snd_sum]
      change v = ∑ j, v j • EuclideanSpace.single j (1:ℝ)
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
  rw [funext fun i => h (z i),ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact F.map_smul_univ _ _

section Path
variable (C : FaceChart T σ θ) {k : ℕ} {F : SlotField k}

/-- The components are jointly continuous up to the caps. -/
theorem components_continuousOn (hF : ∀ I : Fin k → Fin 3,
      ContinuousOn (fun p => F p (axes ∘ I)) (Icc 0 S ×ˢ univ)) (c : ℝ) :
    ContinuousOn (C.components c F) (Icc 0 S ×ˢ univ) := by
  have hX : ContinuousOn (spatialDeriv C.X) (Icc 0 S ×ˢ univ) :=
    (show Optical.Slab.Smooth (Icc 0 S) (spatialDeriv C.X) from
      fun z hz => (C.smooth z hz).spatial).smooth.continuousOn
  have hz (i : Fin 2) (j : Fin 3) : ContinuousOn (fun p : ℝ × R₂ =>
      spatialDeriv C.X (p.1,(c,p.2)) (0,EuclideanSpace.basisFun (Fin 2) ℝ i) j)
        (Icc 0 S ×ˢ univ) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      ((hX.comp (FaceChart.label_continuous c).continuousOn fun _ hp => ⟨hp.1,mem_univ _⟩).clm_apply
        continuousOn_const)
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
  refine (continuousOn_finsetSum univ fun I _ => (continuousOn_finsetProd univ fun a _ =>
    hz (i a) (I a)).mul ((hF I).comp (C.face_continuousOn c) fun _ hp => ⟨hp.1,mem_univ _⟩)).congr
      fun p _ => ?_
  exact slice_value (F (C.face c p)) fun a =>
    spatialDeriv C.X (p.1,(c,p.2)) (0,EuclideanSpace.basisFun (Fin 2) ℝ (i a))

variable {C} (H : Controlled C D) (h : UniformDatum T Λ) (hD : 1 ≤ D) (hK : 0 ≤ K)
    (hp : ∀ r, 0 ≤ profile N u r) (hu : Summable fun j : ℕ => 2^(3*j) * u j^2)
    (hP : ∀ t ∈ Icc 0 S, ∀ x : Space, Optical.AngularGeometry.pull ((T.phase σ).proj (t,x) θ)
      (F (t,x)) = F (t,x))
    (hB : ∀ t ∈ Icc 0 S, ∀ q : FaceLabels,
      (T.phase σ).size (t,C.X (t,q)) θ (F (t,C.X (t,q))) ≤ K * profile N u ‖join q‖)
include H h hD hK hp hP hB

/-- The length of the components is at most a multiple of the profile. -/
theorem components_le (c : ℝ) (ht : t ∈ Icc 0 S) (y : R₂) :
    ‖C.components c F (t,y)‖ ≤ 2^k * ((√Λ*D)^k * K) * profile N u ‖join (c,y)‖ := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hb := hp ‖join (c,y)‖
  have hv (i : Fin 2) : vsize T.slab (t,C.X (t,(c,y))) (C.tangent (t,(c,y)) i) ≤ √Λ*D := by
    let z : Space := spatialDeriv C.X (t,(c,y)) (0,EuclideanSpace.basisFun (Fin 2) ℝ i)
    have h₁ : ‖z‖ ≤ D := by
      refine (H.forward t ht (c,y) _).trans_eq ?_
      rw [join_plane,EuclideanSpace.basisFun_apply]
      simp
    refine (vsize_slice (D := T.slab) (p := (t,C.X (t,(c,y)))) ht z).trans_le ?_
    refine (Real.sqrt_le_sqrt (h.comparison t ht _ z).2).trans ?_
    rw [Real.sqrt_mul (zero_le_one.trans h.one),Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)
  have hs : Optical.PhaseSlab.size T.slab (t,C.X (t,(c,y))) (F (t,C.X (t,(c,y)))) ≤
      K * profile N u ‖join (c,y)‖ := by
    rw [← size_observer (T := T) (σ := σ) (θ := θ) (p := (t,C.X (t,(c,y)))) ht (hP t ht _)]
    exact hB t ht (c,y)
  have he (I : Fin k → Fin 2) : |ScreenJets.entry (C.tangent (t,(c,y))) (F (t,C.X (t,(c,y)))) I| ≤
      (√Λ*D)^k * K * profile N u ‖join (c,y)‖ := by
    refine (apply_le (D := T.slab) (p := (t,C.X (t,(c,y)))) ht _ _).trans ?_
    refine (mul_le_mul hs (Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg _) fun i _ => hv (I i))
      (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  refine (array_le (e := C.tangent (t,(c,y))) (by positivity) he).trans_eq ?_
  rw [Fintype.card_fin]
  push_cast
  ring

include hu in
/-- A field with continuous entries and dominated screen length is a continuous path in `L²(dy)`. -/
theorem component_path (hF : ∀ I : Fin k → Fin 3,
      ContinuousOn (fun p => F p (axes ∘ I)) (Icc 0 S ×ˢ univ)) (c : ℝ) :
    ClassicalPath (s := S) (C.components c F) := by
  let B := 2^k * ((√Λ*D)^k * K)
  have hB₀ : 0 ≤ B := by
    have := zero_le_one.trans hD
    positivity
  let b : R₂ → ℝ := fun y => profile N u ‖join (c,y)‖
  have hle (t : Icc 0 S) (y : R₂) : ‖C.components c F (t.val,y)‖ ≤ B * b y :=
    components_le H h hD hK hp hP hB c t.property y
  have hc := components_continuousOn C hF c
  have hb : Measurable b := profile_measurable.comp
    (join.continuous.comp (Continuous.prodMk_right c)).norm.measurable
  have hi : Integrable (fun y => b y^2) := by
    refine ⟨(hb.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => sq_nonneg _)]
    exact (lintegral_plane hu c).trans_lt ENNReal.ofReal_lt_top
  have hm (t : Icc 0 S) : MemLp (fun y => C.components c F (t.val,y)) 2 volume := by
    have h₁ : Continuous fun y => C.components c F (t.val,y) :=
      hc.comp_continuous (Continuous.prodMk_right t.val) fun y => ⟨t.property,mem_univ _⟩
    refine ⟨h₁.aestronglyMeasurable,?_⟩
    refine (eLpNorm_le_profile (ρ := fun y : R₂ => ‖join (c,y)‖) hB₀ massBound_nonneg hp
      (.of_forall fun y => ?_) (lintegral_plane hu c)).trans_lt ENNReal.ofReal_lt_top
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hle t y)
  refine ⟨fun t => (hm t).toLp _,continuous_iff_continuousAt.mpr fun r => ?_,
    fun t => (hm t).coeFn_toLp⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (dominated_l2 hm (hm r) (.of_forall fun y => ?_)
    (hi.const_mul ((2*B)^2)) (.of_forall fun t => .of_forall fun y => ?_))
  · have h₂ : Continuous fun t : Icc 0 S => C.components c F (t.val,y) :=
      hc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun t => ⟨t.property,mem_univ _⟩
    exact h₂.tendsto r
  · rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    linarith [hle t y,hle r y]

end Path

/-- The five curvature components are continuous in time into `L²(dy)` on every face. -/
theorem curvature_paths {C : FaceChart T σ θ} (H : Controlled C D) (h : UniformDatum T Λ)
    (o : T.slab.Oriented) (hD : 1 ≤ D) (hK : 0 ≤ K) (hp : ∀ r, 0 ≤ profile N u r)
    (hu : Summable fun j : ℕ => 2^(3*j) * u j^2)
    (hB : ∀ t ∈ Icc 0 S, ∀ q : FaceLabels,
      LengthsLe o σ θ (t,C.X (t,q)) (K * profile N u ‖join q‖)) (c : ℝ) :
    C.CurvaturePaths o c := by
  have hf {f : Σ r : ℕ, ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ} (hf : f ∈ T.fields o σ) :
      ClassicalPath (s := S) (C.components c fun p => f.2 p θ) := by
    refine component_path (F := fun p => f.2 p θ) H h hD hK hp hu
      (fun t ht x => T.projected_fields o σ (p := (t,x)) ht θ f hf) (fun t ht q => hB t ht q f hf)
      (fun I => ?_) c
    exact (joint_continuousOn (T.smooth_entries o σ f hf I)).comp
      (continuousOn_id.prodMk continuousOn_const) fun p hp => ⟨hp,mem_univ θ⟩
  have hs {f} (h : f ∈ T.curvatures o σ) : f ∈ T.fields o σ := (sub_fields o σ).1 h
  exact ⟨hf (hs (.head _)),hf (hs (.tail _ (.head _))),hf (hs (.tail _ (.tail _ (.head _)))),
    hf (hs (.tail _ (.tail _ (.tail _ (.head _))))),
    hf (hs (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩

end Curvature.Strategy.Provisional.Tails
