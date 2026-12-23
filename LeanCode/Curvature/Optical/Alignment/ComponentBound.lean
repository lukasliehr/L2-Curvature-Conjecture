import Curvature.Optical.Alignment.Connections
import Curvature.Optical.Alignment.Screen

/-!
# The section derivative of the angular frame components on a slab

The bound of Lemma `st:fd115-3:component-identity` for `S > 0`. The product rule bounds the slice
differential of `w_i = g(W,E_i)` by `|∇W| + |W||A|`. By Bessel's inequality the restriction to the
screen does not increase the length. The time maximum of item 4 dominates every fixed slice.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt identifyPlane)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (ScreenFrame)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Finite-dimensional inequalities -/

section Frame
variable {g : Space →L[ℝ] Space →L[ℝ] ℝ} {E : Fin 3 → Space}
    (ho : ∀ i l, g (E i) (E l) = if i = l then 1 else 0)
include ho

theorem expand_frame (u : Space) : ∑ m, g u (E m) • E m = u :=
  ScreenRules.frame_expand (g := fun _ : Space => g) (E := fun j _ => E j) (x := 0) ho u

/-- The length of a vector is the square sum of its components. -/
theorem parseval_frame (u : Space) : ∑ m, g u (E m) ^ 2 = g u u := by
  have h := congrArg (g u) (expand_frame ho u)
  rw [map_sum] at h
  rw [← h]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul,smul_eq_mul,sq]

/-- Restriction of a covector to two orthonormal vectors does not increase its length. -/
theorem covector_bessel (hs : ∀ u v, g u v = g v u) (hp : ∀ u, 0 ≤ g u u) {e : Fin 2 → Space}
    (he : ∀ a b, g (e a) (e b) = if a = b then 1 else 0) (α : Space →L[ℝ] ℝ) :
    ∑ a, α (e a) ^ 2 ≤ ∑ m, α (E m) ^ 2 := by
  let s := ∑ m, α (E m) • E m
  let q := ∑ a, α (e a) • e a
  have hα (u : Space) : g s u = α u := by
    conv_rhs => rw [← expand_frame ho u]
    simp only [s,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => by rw [hs (E m) u,mul_comm]
  have h₁ : g s s = ∑ m, α (E m) ^ 2 := by
    rw [hα]
    simp only [s,map_sum,map_smul,smul_eq_mul,sq]
  have h₂ : g s q = ∑ a, α (e a) ^ 2 := by
    rw [hα]
    simp only [q,map_sum,map_smul,smul_eq_mul,sq]
  have h₃ : g q q = ∑ a, α (e a) ^ 2 := by
    simp [q,he,Fin.sum_univ_two,sq]
  have h := hp (s - q)
  rw [map_sub,map_sub,sub_apply,sub_apply,hs q s,h₁,h₂,h₃] at h
  linarith

end Frame

/-- Minkowski's inequality for finite rows. -/
theorem row_add {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    √(∑ i, (a i + b i) ^ 2) ≤ √(∑ i, a i ^ 2) + √(∑ i, b i ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℝ ι) (WithLp.toLp 2 b)
  simpa only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs,WithLp.ofLp_add,Pi.add_apply] using h

/-- The product of the connection array with the components of a vector. -/
theorem row_product (A : Fin 3 × Fin 3 × Fin 3 → ℝ) (w : Fin 3 → ℝ) (i : Fin 3) :
    √(∑ m, (∑ l, A (m,l,i) * w l) ^ 2) ≤ √(∑ l, w l ^ 2) * √(∑ I, A I ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h₁ (m : Fin 3) : (∑ l, A (m,l,i) * w l) ^ 2 ≤ (∑ l, w l ^ 2) * ∑ J : Fin 3 × Fin 3,
      A (m,J) ^ 2 := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun l _ => Finset.single_le_sum
      (f := fun r => A (m,l,r) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine (Finset.sum_le_sum fun m _ => h₁ m).trans_eq ?_
  rw [← Finset.mul_sum,← Fintype.sum_prod_type (f := fun I : Fin 3 × Fin 3 × Fin 3 => A I ^ 2)]

theorem column_le (f : Fin 3 × Fin 3 → ℝ) (i : Fin 3) :
    ∑ m, f (m,i) ^ 2 ≤ ∑ I, f I ^ 2 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun m _ => Finset.single_le_sum (f := fun l => f (m,l) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-! ### The slab -/

variable {K Λ S η : ℝ}

namespace Background
variable (B : Background Λ S) (σ : Sign) (θ : Sphere) (v : planeAt θ) {p : Event}

/-- The section differential `d_Pw_i` as a covariant field of the slab. -/
def compD (i : Fin 3) : SlotField 1 := fun p => one ((B.datum.phase σ).gradP θ (B.comp σ θ v i) p)

section Point
variable (hp : p.1 ∈ Icc 0 S)
include hp

/-- The product rule for `w_i = g(W,E_i)` on a slice. -/
theorem comp_deriv (i : Fin 3) (u : Space) :
    fderiv ℝ (fun x => B.comp σ θ v i (p.1,x)) p.2 u =
      B.gradientW σ θ v p ![(0,u),B.frame p i.succ] +
        ∑ j : Fin 3, ∑ l : Fin 3, B.g p u (B.frame p j.succ).2 *
          spatialArray B.toFields (j,l,i) p * B.comp σ θ v l p := by
  have h₁ := metric_rule B.datum.slab (B.slab_W_smooth σ θ v)
    (smoothVector_space (B.frame_smooth i.succ)) hp ((0:ℝ),u)
  have h₂ : fderiv ℝ (fun x => B.comp σ θ v i (p.1,x)) p.2 u =
      diff B.times (fun q => B.datum.slab.metric q
        ((B.datum.phase σ).W q θ ((identifyPlane θ).symm v)) (B.frame q i.succ)) p (0,u) := by
    rw [slice_fderiv (B.comp_smooth σ θ v i) hp]
    exact DFunLike.congr_fun (fderivWithin_congr (fun (q : Event) (hq : q ∈ Lapse.slab S) =>
      (comp_metric B σ θ v hq.1 i).symm) (comp_metric B σ θ v hp i).symm) _
  refine h₂.trans (h₁.trans ?_)
  rw [frame_pair B σ θ v hp i u]
  rfl

/-- The same rule in the directions of the frame. -/
theorem comp_frame_deriv (i m : Fin 3) :
    fderiv ℝ (fun x => B.comp σ θ v i (p.1,x)) p.2 (B.frame p m.succ).2 =
      B.gradientW σ θ v p ![(0,(B.frame p m.succ).2),(0,(B.frame p i.succ).2)] +
        ∑ l : Fin 3, spatialArray B.toFields (m,l,i) p * B.comp σ θ v l p := by
  rw [comp_deriv B σ θ v hp,B.frame_succ (mem_slab hp) i]
  congr 1
  rw [Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [B.spatial_ortho (mem_slab hp),if_pos rfl,one_mul]
  · intro j _ hj
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [B.spatial_ortho (mem_slab hp),if_neg hj.symm,zero_mul,zero_mul]
  · exact fun h => (h (Finset.mem_univ m)).elim

/-- The square sum of the components of W is its squared length. -/
theorem comp_square : ∑ l, B.comp σ θ v l p ^ 2 = B.datum.slab.length p (B.W σ θ v p) ^ 2 := by
  refine (parseval_frame (g := B.g p) (E := fun i => (B.frame p i.succ).2)
    (fun i l => B.spatial_ortho (mem_slab hp) i l) (B.W σ θ v p)).trans ?_
  exact (Real.sq_sqrt (PhaseSlab.slice_nonneg (D := B.datum.slab) hp (B.W σ θ v p))).symm

/-- The slice differential of `w_i` in the common frame. -/
theorem comp_slice_le {k : ℝ} (hW : B.datum.slab.length p (B.W σ θ v p) ≤ k) (i : Fin 3) :
    √(∑ m : Fin 3, fderiv ℝ (fun x => B.comp σ θ v i (p.1,x)) p.2 (B.frame p m.succ).2 ^ 2) ≤
      √(∑ m : Fin 3, B.gradientW σ θ v p
        ![(0,(B.frame p m.succ).2),(0,(B.frame p i.succ).2)] ^ 2) +
          k * √(∑ I, spatialArray B.toFields I p ^ 2) := by
  have h₀ : √(∑ l, B.comp σ θ v l p ^ 2) ≤ k := by
    rw [comp_square B σ θ v hp,Real.sqrt_sq (show 0 ≤ B.datum.slab.length p _ from
      Real.sqrt_nonneg _)]
    exact hW
  simp only [comp_frame_deriv B σ θ v hp]
  exact (row_add _ _).trans (add_le_add le_rfl
    ((row_product (fun I => spatialArray B.toFields I p) (fun l => B.comp σ θ v l p) i).trans
      (mul_le_mul_of_nonneg_right h₀ (Real.sqrt_nonneg _))))

variable {e : Fin 2 → ℝ × Space} (he : ScreenFrame (B.datum.phase σ) p θ e)
include he

omit v in
/-- The vectors of a screen frame are spatial. -/
theorem screen_spatial (a : Fin 2) : e a = (0,(e a).2) := by
  have h : B.datum.slab.metric p (B.datum.slab.T p) (e a) = 0 :=
    (((B.datum.phase σ).laws hp (mem_univ θ)).symm _ _).trans (he.mem a).1
  rw [PhaseSlab.T_pair B.datum.slab hp] at h
  exact Prod.ext ((mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left
    (B.datum.slab.positive p.1 hp p.2).ne') rfl

omit v in
theorem screen_ortho (a b : Fin 2) : B.g p (e a).2 (e b).2 = if a = b then 1 else 0 := by
  have h := he.ortho a b
  rw [screen_spatial B σ θ hp he a,screen_spatial B σ θ hp he b,PhaseSlab.metric_slice] at h
  refine Eq.trans ?_ h
  change _ = _ * 0 * 0 + B.g p (e a).2 (e b).2
  rw [mul_zero,zero_add]

theorem compD_apply (i : Fin 3) (a : Fin 2) : (B.datum.phase σ).gradP θ (B.comp σ θ v i) p (e a) =
    fderiv ℝ (fun x => B.comp σ θ v i (p.1,x)) p.2 (e a).2 := by
  change diff B.times (B.comp σ θ v i) p ((B.datum.phase σ).proj p θ (e a)) = _
  rw [PhaseSlab.proj_of_mem _ (he.mem a),slice_fderiv (B.comp_smooth σ θ v i) hp]
  exact congrArg (fderivWithin ℝ (B.comp σ θ v i) (Lapse.slab S) p)
    (screen_spatial B σ θ hp he a)

/-- The length of `d_Pw_i` is at most the length of the slice differential. -/
theorem compD_le (i : Fin 3) : frameLength e (B.compD σ θ v i p) ≤
    √(∑ m : Fin 3, fderiv ℝ (fun x => B.comp σ θ v i (p.1,x)) p.2 (B.frame p m.succ).2 ^ 2) := by
  have h₂ : frameLength e (B.compD σ θ v i p) =
      √(∑ a, fderiv ℝ (fun x => B.comp σ θ v i (p.1,x)) p.2 (e a).2 ^ 2) := by
    rw [frameLength_eq]
    refine congrArg Real.sqrt ?_
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (· ^ 2) (compD_apply B σ θ v hp he i a)
  rw [h₂]
  exact Real.sqrt_le_sqrt (covector_bessel (g := B.g p) (E := fun i => (B.frame p i.succ).2)
    (fun i l => B.spatial_ortho (mem_slab hp) i l) (B.symmetric p (mem_slab hp))
    (fun u => PhaseSlab.slice_nonneg (D := B.datum.slab) hp u) (screen_ortho B σ θ hp he) _)

end Point

/-- The components of `∇W` in the common frame are smooth on the slab. -/
theorem gradient_continuous (i m : Fin 3) : ContinuousOn (fun q => B.gradientW σ θ v q
    ![(0,(B.frame q m.succ).2),(0,(B.frame q i.succ).2)]) (Lapse.slab S) := by
  have h₁ : ContinuousOn (fun q => fderivWithin ℝ (B.comp σ θ v i) (Lapse.slab S) q
      (B.frame q m.succ)) (Lapse.slab S) :=
    (((B.comp_smooth σ θ v i).fderivWithin B.unique (m := ∞) (by simp)).clm_apply
      (B.frame_smooth m.succ)).continuousOn
  have h₂ : ContinuousOn (fun q => ∑ l : Fin 3, spatialArray B.toFields (m,l,i) q *
      B.comp σ θ v l q) (Lapse.slab S) :=
    continuousOn_finsetSum _ fun l _ => (B.conn_smooth m.succ l.succ i.succ).continuousOn.mul
      (B.comp_smooth σ θ v l).continuousOn
  refine (h₁.sub h₂).congr fun q hq => ?_
  have h := comp_frame_deriv B σ θ v hq.1 i m
  rw [slice_fderiv (B.comp_smooth σ θ v i) hq.1] at h
  have h' : fderivWithin ℝ (B.comp σ θ v i) (Lapse.slab S) q (B.frame q m.succ) =
      fderivWithin ℝ (B.comp σ θ v i) (Lapse.slab S) q (0,(B.frame q m.succ).2) :=
    congrArg _ (B.frame_succ hq m)
  change _ = fderivWithin ℝ (B.comp σ θ v i) (Lapse.slab S) q (B.frame q m.succ) - _
  rw [h',h,add_sub_cancel_right]

/-- The slice components of a tensor in the common frame are bounded by its observer length. -/
theorem common_components_le {p : Event} (hp : p.1 ∈ Icc 0 S)
    (F : (ℝ × Space) [×2]→L[ℝ] ℝ) :
    ∑ I : Fin 3 × Fin 3, F ![(0,(B.frame p I.1.succ).2),(0,(B.frame p I.2.succ).2)] ^ 2 ≤
      PhaseSlab.size B.datum.slab p F ^ 2 := by
  have ho := fun i l => B.spatial_ortho (mem_slab hp) i l
  have hl : LinearIndependent ℝ fun i : Fin 3 => (B.frame p i.succ).2 := by
    refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
    have h := congrArg (fun w => B.g p w (B.frame p l.succ).2) hc
    simpa [map_sum,ho] using h
  let b := basisOfLinearIndependentOfCardEqFinrank hl (by simp)
  have hb (i : Fin 3) : b i = (B.frame p i.succ).2 := by simp [b]
  have h := slice_components_le B.datum.slab hp (c := b) (fun i l => by
    rw [hb,hb]
    exact ho i l) F
  simpa only [hb] using h

theorem gradient_le {p : Event} (hp : p.1 ∈ Icc 0 S) (i : Fin 3) :
    √(∑ m : Fin 3, B.gradientW σ θ v p
      ![(0,(B.frame p m.succ).2),(0,(B.frame p i.succ).2)] ^ 2) ≤ B.lengthW σ θ v p := by
  exact Real.sqrt_le_iff.mpr ⟨PhaseSlab.size_nonneg _ _,
    (column_le (fun I => B.gradientW σ θ v p
      ![(0,(B.frame p I.1.succ).2),(0,(B.frame p I.2.succ).2)]) i).trans
        (B.common_components_le hp (B.gradientW σ θ v p))⟩

end Background

/-- The constant of the second assertion of `st:fd115-3:component-identity`. -/
def componentConstant (K : ℝ) : ℝ :=
  K * (1 + traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K))

namespace SlabData
variable {P : Heat.Profiles} (D : SlabData P K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ) {t : ℝ}

theorem X_continuous (_ : t ∈ Icc 0 S) : Continuous fun y : R₂ => D.X σ θ c t y :=
  (D.labels.graph σ θ t).continuous.comp (continuous_const.prodMk continuous_id)

/-- A continuous function on the slab is continuous on every fixed section. -/
theorem section_continuous {f : Event → ℝ} (hf : ContinuousOn f (Lapse.slab S))
    (ht : t ∈ Icc 0 S) : Continuous fun y : R₂ => f (t,D.X σ θ c t y) :=
  hf.comp_continuous (continuous_const.prodMk (D.X_continuous σ θ c ht))
    fun _ => ⟨ht,mem_univ _⟩

/-- Every fixed slice is dominated by the time maximum of the ray. -/
theorem slice_le_max {f : Event → ℝ} {g : R₂ → ℝ} (hg : ∀ y, |g y| ≤ |f (t,D.X σ θ c t y)|)
    (ht : t ∈ Icc 0 S) : eLpNorm g 2 volume ≤ (D.chart σ θ).maxNorm c S f := by
  refine eLpNorm_mono_enorm fun y => ?_
  rw [enorm_eq_self,Real.enorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (hg y)).trans
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 S) =>
      ENNReal.ofReal |f ((D.chart σ θ).face c (s,y))|) t ht)

/-- The second assertion of `st:fd115-3:component-identity` for `0 < S ≤ 1`. -/
theorem component_bound {v : planeAt θ} (hv : ‖v‖ = 1) (i : Fin 3) (ht : t ∈ Icc 0 S) :
    eLpNorm (fun y => (D.planar σ θ c).A.magnitude
      ((D.chart σ θ).planeField c (D.compD σ θ v i)) (t,y)) 2 volume ≤
        ENNReal.ofReal (componentConstant K * η) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hη := D.range.1
  have hq (y : R₂) : ((t,D.X σ θ c t y) : Event) ∈ Lapse.slab S := ⟨ht,mem_univ _⟩
  let a : R₂ → ℝ := fun y => √(∑ m : Fin 3, D.gradientW σ θ v (t,D.X σ θ c t y)
    ![(0,(D.frame (t,D.X σ θ c t y) m.succ).2),(0,(D.frame (t,D.X σ θ c t y) i.succ).2)] ^ 2)
  let A : R₂ → ℝ := fun y => √(∑ I, spatialArray D.toFields I (t,D.X σ θ c t y) ^ 2)
  have ha : Continuous a := (continuous_finsetSum _ fun m _ =>
    (D.section_continuous σ θ c (D.gradient_continuous σ θ v i m) ht).pow 2).sqrt
  have hA : Continuous A := (continuous_finsetSum _ fun I _ =>
    (D.section_continuous σ θ c (D.conn_smooth I.1.succ I.2.1.succ I.2.2.succ).continuousOn
      ht).pow 2).sqrt
  have h₁ (y : R₂) : ‖(D.planar σ θ c).A.magnitude
      ((D.chart σ θ).planeField c (D.compD σ θ v i)) (t,y)‖ ≤ a y + K * A y := by
    rw [(D.planar σ θ c).magnitude_frame,Real.norm_of_nonneg (frameLength_nonneg _ _)]
    exact (Background.compD_le D.toBackground σ θ v ht
      ((D.planar σ θ c).screen_frame (z := (t,y)) ht) i).trans
        (Background.comp_slice_le D.toBackground σ θ v ht (D.bounded σ θ v hv _ (hq y)) i)
  have h₂ : eLpNorm a 2 volume ≤ ENNReal.ofReal (K*η) := by
    refine (D.slice_le_max σ θ c (f := D.lengthW σ θ v) (fun y => ?_) ht).trans
      ((le_self_add.trans le_self_add).trans (D.angular σ θ c v hv))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (D.gradient_le σ θ v (hq y).1 i).trans (le_abs_self _)
  have h₃ : eLpNorm A 2 volume ≤
      ENNReal.ofReal (traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K*η)) := by
    obtain ⟨hF,-,h⟩ := D.slab_trace (σ := σ) (θ := θ) (c := c) (U := spatialArray D.toFields)
      (fun I => D.conn_smooth I.1.succ I.2.1.succ I.2.2.succ) ENNReal.ofReal_lt_top ht
      (D.spatial t ht)
    rw [ENNReal.ofReal_mul (traceCost_nonneg _ (by positivity))]
    refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (.of_forall fun y => ?_))) h
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  refine (eLpNorm_mono_real h₁).trans ((eLpNorm_add_le ha.aestronglyMeasurable
    (hA.aestronglyMeasurable.const_mul K) (by norm_num)).trans ?_)
  have h₄ : eLpNorm (fun y => K * A y) 2 volume ≤ ENNReal.ofReal K *
      ENNReal.ofReal (traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K*η)) := by
    refine (eLpNorm_const_smul_le (c := K) (f := A)).trans ?_
    rw [Real.enorm_of_nonneg hK]
    exact mul_le_mul_right h₃ _
  refine (add_le_add h₂ h₄).trans_eq ?_
  have ht₀ := traceCost_nonneg (Fin 3 × Fin 3 × Fin 3) (K := K^5) (by positivity)
  rw [← ENNReal.ofReal_mul hK,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [componentConstant]
  ring

end SlabData
end Curvature.Optical.Alignment
