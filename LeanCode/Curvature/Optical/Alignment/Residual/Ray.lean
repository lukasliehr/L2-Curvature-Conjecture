import Curvature.Optical.Alignment.Gradients.SlabBound
import Curvature.Optical.Alignment.Residual.Start
import Curvature.Optical.CapProducts.RayTransport.Lengths
import Curvature.Optical.MassiveShear.NormalBounds

/-!
# The components of W along the rays

The time derivative in the proof of Lemma `st:fd115-3:residual`. Along the velocity `nL` of the rays
the component `w_i = g(W,E_i)` has the derivative
`𝐠(𝐃_{nL}W,E_i) + n∑_l((A_0)_{li} + ∑_j N^j(A_j)_{li})w_l`. The first term costs `√2|𝐃W|`, because
the observer length of L is `√2`. The second term is at most `|W|(|A_0| + |A|)`, because N is a
unit vector.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt identifyPlane)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (vsize)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

/-- Cauchy's inequality for finite sums. -/
theorem sum_pair_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    |∑ i, a i * b i| ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

namespace Background
variable (B : Background Λ S) (σ : Sign) (θ : Sphere) (v : planeAt θ) {p : Event}

/-- The derivative of the component `w_i` along the velocity `nL` of the rays. -/
def rayRate (i : Fin 3) (p : Event) : ℝ := fderivWithin ℝ (B.comp σ θ v i) (Lapse.slab S) p
  (B.datum.slab.n p • (B.datum.phase σ).L p θ)

section Point
variable (hp : p.1 ∈ Icc 0 S)
include hp

/-- The derivative of the frame along T, paired with W, is given by the temporal array. -/
theorem frame_pair_time (i : Fin 3) : B.datum.slab.metric p
    ((B.datum.phase σ).W p θ ((identifyPlane θ).symm v))
      (B.datum.slab.cov p (fun q => B.frame q i.succ) (B.datum.slab.T p)) =
    ∑ l : Fin 3, temporalArray B.toFields (l,i) p * B.comp σ θ v l p := by
  have hz := mem_slab hp
  have hT : B.datum.slab.T p = B.frame p 0 := (B.adapted p hz).symm
  have hc (l : Fin 3) : B.datum.slab.metric p (B.frame p l.succ)
      (B.datum.slab.cov p (fun q => B.frame q i.succ) (B.datum.slab.T p)) =
        temporalArray B.toFields (l,i) p := by
    rw [hT]
    refine Eq.trans ?_ (B.conn_eq hz 0 l.succ i.succ).symm
    refine (((B.datum.phase σ).laws hp (mem_univ θ)).symm _ _).trans ?_
    exact congrArg (fun a : ℝ × Space →L[ℝ] ℝ × Space =>
      B.metric p (a (B.frame p 0)) (B.frame p l.succ)) (B.product_cov p _)
  conv_lhs => rw [W_slab B σ θ v hp,spatial_expand B hp (B.W σ θ v p),map_sum,sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,smul_apply,smul_eq_mul,hc l]
  exact mul_comm _ _

/-- The derivative of the components along the rays. -/
theorem rayRate_eq (i : Fin 3) : B.rayRate σ θ v i p = B.datum.slab.n p *
    (B.gradientW σ θ v p ![(B.datum.phase σ).L p θ,B.frame p i.succ] +
      (∑ l : Fin 3, temporalArray B.toFields (l,i) p * B.comp σ θ v l p +
        ∑ j : Fin 3, B.normalComp σ θ j p *
          ∑ l : Fin 3, spatialArray B.toFields (j,l,i) p * B.comp σ θ v l p)) := by
  have h₁ := metric_rule B.datum.slab (B.slab_W_smooth σ θ v)
    (smoothVector_space (B.frame_smooth i.succ)) hp ((B.datum.phase σ).L p θ)
  have h₂ : fderivWithin ℝ (B.comp σ θ v i) (Lapse.slab S) p ((B.datum.phase σ).L p θ) =
      diff B.times (fun q => B.datum.slab.metric q
        ((B.datum.phase σ).W q θ ((identifyPlane θ).symm v)) (B.frame q i.succ)) p
          ((B.datum.phase σ).L p θ) :=
    DFunLike.congr_fun (fderivWithin_congr (fun (q : Event) (hq : q ∈ Lapse.slab S) =>
      (comp_metric B σ θ v hq.1 i).symm) (comp_metric B σ θ v hp i).symm) _
  have h₃ : B.datum.slab.metric p ((B.datum.phase σ).W p θ ((identifyPlane θ).symm v))
      (B.datum.slab.cov p (fun q => B.frame q i.succ) ((B.datum.phase σ).L p θ)) =
        ∑ l : Fin 3, temporalArray B.toFields (l,i) p * B.comp σ θ v l p +
          ∑ j : Fin 3, B.normalComp σ θ j p *
            ∑ l : Fin 3, spatialArray B.toFields (j,l,i) p * B.comp σ θ v l p := by
    rw [show (B.datum.phase σ).L p θ = B.datum.slab.T p + (0,B.datum.V σ p θ) from
      congrArg (B.datum.slab.T p + ·) (B.datum.phase_N hp),map_add,map_add,
      frame_pair_time B σ θ v hp i,frame_pair B σ θ v hp i]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  rw [rayRate,map_smul,smul_eq_mul,h₂]
  exact congrArg (B.datum.slab.n p * ·) (h₁.trans (congrArg _ h₃))

omit v in
/-- The components of the unit normal. -/
theorem normalComp_square : ∑ j, B.normalComp σ θ j p ^ 2 = 1 :=
  (parseval_frame (g := B.g p) (E := fun i => (B.frame p i.succ).2)
    (fun i l => B.spatial_ortho (mem_slab hp) i l) (B.datum.V σ p θ)).trans (B.datum.V_unit hp)

/-- The size of the derivative along the rays. -/
theorem rayRate_le {k : ℝ} (hW : B.datum.slab.length p (B.W σ θ v p) ≤ k) (i : Fin 3) :
    |B.rayRate σ θ v i p| ≤ √2 * B.lengthW σ θ v p +
      k * (√(∑ I, temporalArray B.toFields I p ^ 2) + √(∑ I, spatialArray B.toFields I p ^ 2)) := by
  have hz := mem_slab hp
  have hn : B.datum.slab.n p ∈ Icc (1/2:ℝ) 1 := B.lapse p hz
  have hw : √(∑ l, B.comp σ θ v l p ^ 2) ≤ k := by
    rw [comp_square B σ θ v hp,Real.sqrt_sq (show 0 ≤ B.datum.slab.length p _ from
      Real.sqrt_nonneg _)]
    exact hW
  have hk : 0 ≤ k := (Real.sqrt_nonneg _).trans hw
  have h₁ : |B.gradientW σ θ v p ![(B.datum.phase σ).L p θ,B.frame p i.succ]| ≤
      √2 * B.lengthW σ θ v p := by
    have hL : vsize B.datum.slab p ((B.datum.phase σ).L p θ) = √2 := by
      have h := MassiveShear.vsize_null (P := B.datum.phase σ) (p := p) (θ := θ) hp (mem_univ θ) 1 0
      rw [one_smul,zero_smul,add_zero] at h
      rw [← Real.sqrt_sq (show 0 ≤ vsize B.datum.slab p _ from Real.sqrt_nonneg _),h]
      norm_num
    have hE : vsize B.datum.slab p (B.frame p i.succ) = 1 := by
      have h := Buffer.vsize_spatial (D := B.datum.slab) (p := p) hp (B.frame p i.succ).2
      rw [← B.frame_succ hz i] at h
      have h' : B.datum.slab.slice p (B.frame p i.succ).2 (B.frame p i.succ).2 = 1 :=
        (B.spatial_ortho hz i i).trans (if_pos rfl)
      rw [← Real.sqrt_sq (show 0 ≤ vsize B.datum.slab p _ from Real.sqrt_nonneg _),h,h',
        Real.sqrt_one]
    have h := CapProducts.value_le B.datum.slab hp (B.gradientW σ θ v p)
      ![(B.datum.phase σ).L p θ,B.frame p i.succ]
    rw [Fin.prod_univ_two,Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    change B.lengthW σ θ v p * (vsize B.datum.slab p ((B.datum.phase σ).L p θ) *
      vsize B.datum.slab p (B.frame p i.succ)) = _
    rw [hL,hE,mul_one,mul_comm]
  have h₂ : |∑ l : Fin 3, temporalArray B.toFields (l,i) p * B.comp σ θ v l p| ≤
      k * √(∑ I, temporalArray B.toFields I p ^ 2) := by
    refine (sum_pair_le _ _).trans ((mul_comm _ _).trans_le (mul_le_mul hw
      (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) hk))
    rw [Fintype.sum_prod_type (f := fun I : Fin 3 × Fin 3 => temporalArray B.toFields I p ^ 2)]
    exact Finset.sum_le_sum fun l _ => Finset.single_le_sum
      (f := fun i => temporalArray B.toFields (l,i) p ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
  have h₃ : |∑ j : Fin 3, B.normalComp σ θ j p *
      ∑ l : Fin 3, spatialArray B.toFields (j,l,i) p * B.comp σ θ v l p| ≤
        k * √(∑ I, spatialArray B.toFields I p ^ 2) := by
    refine (sum_pair_le _ _).trans ?_
    rw [normalComp_square B σ θ hp,Real.sqrt_one,one_mul]
    exact (row_product (fun I => spatialArray B.toFields I p) (fun l => B.comp σ θ v l p)
      i).trans (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))
  rw [rayRate_eq B σ θ v hp,abs_mul,abs_of_nonneg (by linarith [hn.1])]
  refine (mul_le_of_le_one_left (abs_nonneg _) hn.2).trans ?_
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add h₁ ((abs_add_le _ _).trans (add_le_add h₂ h₃)))

end Point

theorem residual_smooth (O : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (B.residual σ θ O v i) (Lapse.slab S) :=
  (B.comp_smooth σ θ v i).sub contDiffOn_const

end Background
end Curvature.Optical.Alignment
