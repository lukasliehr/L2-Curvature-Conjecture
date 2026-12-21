import Curvature.Einstein.State.Intersection.Space
import Curvature.Einstein.State.Product.Basic
import Curvature.Einstein.State.Evaluation

/-!
# Continuous linear maps from H² into L⁶ and L∞

The real physical realization is the same at orders one and two.
Use the homogeneous Sobolev inequality at order one and the continuous
representative at order two. Matching the two almost-everywhere
representatives gives a map into the sum-norm intersection.

See `st:a15-wave:iteration`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (Hs S₃ S₃_pos)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ∞} {I : Set ℝ} {u : Field V}

namespace Intersection

theorem six_estimate (v : Order V 2) :
    let f := Hs.realPhysical (Nat.cast_nonneg 2) v
    MemLp (f : Domain → V) 6 volume ∧ (eLpNorm f 6 volume).toReal ≤ S₃ * ‖v‖ := by
  intro f
  have hn : (1:ℝ) ≤ ↑(2:ℕ) := by norm_num
  let w : Hs.realSpace 1 3 V := ⟨Hs.lower hn v.val,Hs.lower_mem_realSpace hn v.property⟩
  have he : Hs.realPhysical zero_le_one w = f := by
    apply Sobolev.embedL2_injective
    rw [Hs.embedL2_realPhysical,show f = Hs.realPhysical (Nat.cast_nonneg 2) v from rfl,
      Hs.embedL2_realPhysical]
    change Hs.physical zero_le_one (Hs.lower hn v.val) = _
    simp only [Hs.physical,ContinuousLinearMap.comp_apply,Hs.lower_trans]
  obtain ⟨G,hG⟩ := Hs.real_exists_gradient w
  have hG' : ‖G‖ ≤ ‖v‖ := by
    refine le_trans (b := ‖w‖) ?_ (Hs.norm_lower_le hn v.val)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Hs.real_norm_one_sq hG]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨hm,hb,_⟩ := Sobolev.Homogeneous.h1_l6 ℝ (G := ⇑G) (Lp.memLp _) hG.2
    (fun j => (Lp.memLp G).eval_piLp j)
  rw [he] at hm hb
  rw [← Lp.enorm_def] at hb
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (enorm_ne_top (x := G))) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal S₃_pos.le,toReal_enorm] at hh
  exact ⟨hm,hh.trans (mul_le_mul_of_nonneg_left hG' S₃_pos.le)⟩

def six : Order V 2 →L[ℝ] Six V := by
  let f := Hs.realPhysical (d := 3) (E := V) (Nat.cast_nonneg 2)
  let L : Order V 2 →ₗ[ℝ] Six V :=
    { toFun := fun v => (six_estimate v).1.toLp _
      map_add' := by
        intro v w
        apply Lp.ext
        refine (six_estimate (v+w)).1.coeFn_toLp.trans ?_
        change (f (v+w) : Domain → V) =ᵐ[volume] _
        rw [map_add]
        exact (Lp.coeFn_add _ _).trans (((six_estimate v).1.coeFn_toLp.symm.add
          (six_estimate w).1.coeFn_toLp.symm).trans (Lp.coeFn_add _ _).symm)
      map_smul' := by
        intro c v
        apply Lp.ext
        refine (six_estimate (c • v)).1.coeFn_toLp.trans ?_
        change (f (c • v) : Domain → V) =ᵐ[volume] _
        rw [map_smul]
        exact (Lp.coeFn_smul _ _).trans (((six_estimate v).1.coeFn_toLp.symm.const_smul c).trans
          (Lp.coeFn_smul _ _).symm) }
  refine L.mkContinuous S₃ fun v => ?_
  change ‖(six_estimate v).1.toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  exact (six_estimate v).2

def sup : Order V 2 →L[ℝ] Sup V :=
  boundedClass.comp (Hs.representativeMap (d := 3) (s := ↑(2:ℕ)) (by norm_num))

theorem six_ae (v : Order V 2) :
    (six v : Domain → V) =ᵐ[volume] Hs.realPhysical (Nat.cast_nonneg 2) v :=
  (six_estimate v).1.coeFn_toLp

theorem sup_ae (v : Order V 2) :
    (sup v : Domain → V) =ᵐ[volume] Hs.realPhysical (Nat.cast_nonneg 2) v :=
  (boundedClass_ae _).trans (Hs.realRepresentative_ae (by norm_num) v _)

def embed : Order V 2 →L[ℝ] Intersection V :=
  ((WithLp.prodContinuousLinearEquiv 1 ℝ (Six V) (Sup V)).symm.toContinuousLinearMap.comp
    (six.prod sup)).codRestrict _ (fun v => (six_ae v).trans (sup_ae v).symm)

theorem embed_ae (v : Order V 2) :
    ((embed v).val.fst : Domain → V) =ᵐ[volume] Hs.realPhysical (Nat.cast_nonneg 2) v :=
  six_ae v

end Intersection

theorem Curve.intersection (h : Curve I k u) : IntersectionPath I u :=
  ⟨Intersection.embed ∘ h.atOrder 2,
    Intersection.embed.continuous.comp_continuousOn (h.regular 2).continuousOn,
    fun _ ht => (Intersection.embed_ae _).trans (h.represents 2 ht)⟩

end Curvature.Einstein.Iteration
