import Curvature.Optical.FixedFace.Cap.IncomingTurn
import Curvature.Optical.FixedFace.CurvatureSize

/-!
# Pointwise bounds for the incoming derivatives

For `st:fd109-1:energy-incoming`. The evolution equation `∇^E_T k = 𝓔 - n⁻¹∇²n + k²` and
`B = 2T-L` express the row `(∇^E_B k)(V,·)` by the electric form, which is a good curvature row,
by the lapse Hessian, by `k²` and by the derivative along L. The derivatives `Bδ` and `∇^P_B κ`
differ from this row by products of `w_B = ∇^E_B V` with k.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open DivCurl (arrayNorm arrayNorm_contract arrayNorm_nonneg arrayNorm_sq)
open Heat.Plane (X)
open Lapse (arrayNorm_smul arrayNorm_three)
open Lapse.Framed (len len_nonneg)
open NormalizedPhase.Interval
open Projection
open Sharp.Frame (SlabField Smooth)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

theorem entry_le {ι : Type*} [Fintype ι] (P : ι → ℝ) (i : ι) : |P i| ≤ arrayNorm P :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => P i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

variable {S Λ η K : ℝ} (B : Lapse.Data S Λ η) {p : ChartPoint}

/-- The electric form `𝓔(Y,Z) = g(R(Y,T)T,Z)` as a continuous bilinear form. -/
def electricForm (p : ChartPoint) : Form ChartSpace :=
  pullForm (ContinuousLinearMap.inr ℝ ℝ ChartSpace)
    ((B.metric p).comp (((B.curvature p).flip (B.T p)).flip (B.T p)))

theorem electricForm_apply (p : ChartPoint) (Y Z : ChartSpace) :
    electricForm B p Y Z = electric B p Y Z := rfl

/-- The evolution equation `∇^E_T k = 𝓔 - n⁻¹∇²n + k²` in the adapted frame. -/
theorem time_entry (hp : p ∈ Lapse.slab S) (i j : Fin 3) :
    slotEntry B B.kk i j p (B.e 0 p) = electric B p (slotFrame B p i) (slotFrame B p j) -
      (B.n p)⁻¹ * B.entry (B.hess B.n) i j p + ∑ l, B.kk i l p * B.kk l j p := by
  have hq : incl (point B p) = p := incl_point hp
  have h := (setting B).k_evolution i j (point B p)
  have h₁ : (setting B).nablaTk i j (point B p) = slotEntry B B.kk i j p (B.e 0 p) := by
    have hk : (setting B).k i j = B.kk i j ∘ incl := funext fun q => setting_k B q i j
    have hT : (setting B).T ((setting B).k i j) (point B p) =
        fderivWithin ℝ (B.kk i j) (Lapse.slab S) p (B.e 0 p) := by
      rw [hk]
      refine (setting_deriv B (point B p) (B.kk_smooth i j) _).trans ?_
      rw [dι_e,hq]
    have hA (a b : Fin 3) : (setting B).q (point B p) a b =
        B.Aform p (B.e 0 p) a.succ b.succ := by
      change (setting B).A 0 (point B p) a.succ b.succ = _
      rw [setting_A,hq]
      rfl
    rw [Connection.Setting.nablaTk,hT,slotEntry]
    simp only [hA,setting_k,hq]
  have h₂ : (setting B).electric i j (point B p) =
      electric B p (slotFrame B p i) (slotFrame B p j) := by
    rw [Connection.Setting.electric]
    refine ((setting B).metric.symm _ _ _).trans ?_
    refine ((setting B).metric.lower_mixed _ _ _ _).symm.trans ?_
    rw [(setting B).metric.pair_symmetry]
    refine (four B (point B p) _ _ _ _).trans ?_
    rw [dι_e,dι_e,dι_e,hq,B.e_zero hp,B.e_succ hp i,B.e_succ hp j]
    rfl
  rw [h₁,h₂,lapse_eq,setting_hessian,hq] at h
  rw [h,Connection.Setting.kSq]
  simp only [setting_k,hq]

namespace Charts

variable {B} (C : Charts B K)

/-! ## The derivatives of the V rows of k -/

/-- The derivative of `δ = k(V,V)` in any direction. -/
theorem delta_derivative (hp : p ∈ Lapse.slab S) (W : ChartPoint) :
    fderivWithin ℝ C.delta (Lapse.slab S) p W =
      nablaE B.toFramed (fun y => two (B.product.k y)) p W ![V B C.U p,V B C.U p] +
        (B.product.k p (turn C p W) (V B C.U p) + B.product.k p (V B C.U p) (turn C p W)) := by
  have hR : ContDiffOn ℝ ∞ (fun z => two (B.product.k z)) (Lapse.slab S) :=
    Projection.two_smooth B.second_smooth
  have h := nablaE_rule B hp ((hR p hp).differentiableWithinAt (by simp))
    (Y := fun _ : Fin 2 => V B C.U) (fun _ => V_diff C hp) W
  have he : (fun _ : Fin 2 => V B C.U p) = ![V B C.U p,V B C.U p] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  rw [Fin.sum_univ_two,he] at h
  exact h

/-- The derivative of `κ = k(V,·)` in any direction, on a screen vector. -/
theorem kappa_derivative (hp : p ∈ Lapse.slab S) {f : ChartSpace}
    (hf : B.g p (V B C.U p) f = 0) (W : ChartPoint) :
    C.nablaP (fun y => one (C.kappa y)) p W (fun _ => f) =
      nablaE B.toFramed (fun y => two (B.product.k y)) p W ![V B C.U p,f] +
        B.product.k p (turn C p W) f - B.g p (turn C p W) f * C.delta p := by
  let Y (y : ChartPoint) : ChartSpace := orth (B.g y) (V B C.U y) f
  have hY : DifferentiableWithinAt ℝ Y (Lapse.slab S) p :=
    ((C.orth_smooth p hp).differentiableWithinAt (by simp)).clm_apply
      (differentiableWithinAt_const _)
  have hYp : Y p = f := by
    change orth (B.g p) (V B C.U p) f = f
    rw [orth_apply,hf,zero_smul,sub_zero]
  have hYV (y : ChartPoint) (hy : y ∈ Lapse.slab S) : B.g y (V B C.U y) (Y y) = 0 := by
    change B.g y (V B C.U y) (orth (B.g y) (V B C.U y) f) = 0
    rw [orth_apply,map_sub,map_smul,C.V_unit hy,smul_eq_mul,mul_one,sub_self]
  set Z := (B.derivative (fun y => (0,Y y)) p W).2
  have hk : ContDiffOn ℝ ∞ B.product.k (Lapse.slab S) := B.second_smooth
  have h₁ := C.nablaP_rule (R := fun y => one (C.kappa y)) hp
    (((one_smooth (hk.clm_apply C.V_smooth.smooth)) p hp).differentiableWithinAt (by simp))
      (Y := fun _ : Fin 1 => Y) (fun _ => hY) (fun _ => hYV) W
  have hZ : vec (slice B.toFramed id (Lapse.slab S)) (Lapse.slab S) Y p W = Z := by
    refine (vec_along (B := B.toFramed) (φ := id) hY (mapsTo_id _) differentiableWithinAt_id
      (B.unique p hp) hp W).trans ?_
    rw [slab_deriv B.length hp]
    rfl
  have h₂ := nablaE_rule B hp ((two_smooth hk p hp).differentiableWithinAt (by simp))
    (Y := ![V B C.U,Y]) (Fin.forall_fin_two.mpr ⟨V_diff C hp,hY⟩) W
  have he : (fun y => one (C.kappa y) fun _ : Fin 1 => Y y) =
      fun y => two (B.product.k y) fun i => (![V B C.U,Y] : Fin 2 → _) i y := rfl
  have hu : (fun i => (![V B C.U,Y] : Fin 2 → _) i p) = ![V B C.U p,f] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,hYp⟩)
  have hc : B.g p (turn C p W) f + B.g p (V B C.U p) Z = 0 := by
    have hg : DifferentiableWithinAt ℝ B.g (Lapse.slab S) p := metric_diff (B := B.toFramed) hp
    have hL := ((hg.hasFDerivWithinAt.clm_apply
      (V_diff C hp).hasFDerivWithinAt).clm_apply hY.hasFDerivWithinAt).fderivWithin (B.unique p hp)
    have h0 : fderivWithin ℝ (fun y => B.g y (V B C.U y) (Y y)) (Lapse.slab S) p = 0 := by
      rw [fderivWithin_congr hYV (hYV p hp)]
      exact fderivWithin_const_apply _
    have h := DFunLike.congr_fun (hL.symm.trans h0) W
    have hZ' : Z = fderivWithin ℝ Y (Lapse.slab S) p W + (B.Γ p W (0,Y p)).2 := by
      have h := ((hasFDerivWithinAt_const (0:ℝ) p (Lapse.slab S)).prodMk
        hY.hasFDerivWithinAt).fderivWithin (B.unique p hp)
      change (B.derivative (fun y => (0,Y y)) p W).2 = _
      rw [Lapse.Fields.derivative,add_apply,h]
      rfl
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,
      slice_compatible hp,hYp] at h
    rw [turn_vec C hp,hZ',hYp,map_add,map_add,add_apply]
    linarith only [h]
  rw [he] at h₁
  have h := h₁.symm.trans h₂
  rw [Fin.sum_univ_one,Fin.sum_univ_two,hu,hZ] at h
  have t₁ : one (C.kappa p) (update (fun _ : Fin 1 => Y p) 0
      (orth (B.g p) (V B C.U p) Z)) = B.product.k p (V B C.U p) Z -
        B.g p (V B C.U p) Z * C.delta p := by
    rw [one_apply,update_self,orth_apply,map_sub,map_smul,smul_eq_mul]
    rfl
  have t₂ : two (B.product.k p) (update ![V B C.U p,f] 0
      (B.derivative (fun y => (0,(![V B C.U,Y] : Fin 2 → _) 0 y)) p W).2) =
        B.product.k p (turn C p W) f := by
    rw [two_apply,update_self,update_of_ne (by simp)]
    rfl
  have t₃ : two (B.product.k p) (update ![V B C.U p,f] 1
      (B.derivative (fun y => (0,(![V B C.U,Y] : Fin 2 → _) 1 y)) p W).2) =
        B.product.k p (V B C.U p) Z := by
    rw [two_apply,update_self,update_of_ne (by simp)]
    rfl
  rw [t₁,t₂,t₃,hYp] at h
  linear_combination h + C.delta p * hc

/-! ## The V row along the face -/

variable (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs
local notation "D" => domain s

/-- The V row of the electric form is a good curvature row. -/
theorem electric_row (hz : z ∈ D) (j : Fin 3) :
    |electric B (C.faceIn v z) (V B C.U (C.faceIn v z)) (C.screenTriple v hs z j)| ≤
      8 * C.curvatureSize v hs z := by
  have h₀ : dι (C.face v z) ((𝓐).nullTuple z 0) = B.T (C.faceIn v z) :=
    (congrArg (dι (C.face v z)) ((𝓐).nullBasis_apply hz 0)).symm.trans (C.null_zero v hs hz)
  have h₃ : dι (C.face v z) ((𝓐).nullTuple z 3) = (0,V B C.U (C.faceIn v z)) :=
    (congrArg (dι (C.face v z)) ((𝓐).nullBasis_apply hz 3)).symm.trans (C.null_three v hs hz)
  obtain ⟨a,ha⟩ : ∃ a : Slot, dι (C.face v z) ((𝓐).nullTuple z a) =
      (0,C.screenTriple v hs z j) := by
    refine Fin.cases ⟨3,h₃⟩ (fun i => ?_) j
    have h := (C.push_face v hs hz ((𝓐).frame z i.succ)).trans (C.face_screen v hs hz i)
    rw [(𝓐).push_frame_succ] at h
    fin_cases i
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have h := (𝓐).normal_row (vacuum B _) hz a 0
  rw [← (𝓐).metric.lower_mixed,← C.curvatureSize_goodRows v hs] at h
  have he : (𝓐).metric.four ((𝓐).Φ z) ((𝓐).nullTuple z 3) ((𝓐).nullTuple z 0)
      ((𝓐).nullTuple z a) ((𝓐).nullTuple z 0) =
        electric B (C.faceIn v z) (V B C.U (C.faceIn v z)) (C.screenTriple v hs z j) := by
    refine (four B (C.face v z) _ _ _ _).trans ?_
    rw [h₀,h₃,ha,C.incl_face v (times_mem hs hz)]
    rfl
  rw [← he]
  exact h

/-- The bound for the part of `∇^E_B k` other than the electric form. -/
def remainder (z : Base) : ℝ := 2 * len (secondEntries B) (C.faceIn v z) ^ 2 +
  4 * B.hessianLength B.n (C.faceIn v z) + √(C.spatialSq v hs z)

theorem remainder_size (hz : z ∈ D) : size (slotFrame B (C.faceIn v z))
    (nablaE B.toFramed (fun y => two (B.product.k y)) (C.faceIn v z)
      (Lbar B C.U (C.faceIn v z)) - (2:ℝ) • two (electricForm B (C.faceIn v z))) ≤
        C.remainder v hs z := by
  have hp := C.face_mem v hs hz
  set p := C.faceIn v z
  have hn := B.n_pos hp
  have hi : (B.n p)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hn two_pos,← one_div]
    exact (B.lapse p hp).1
  have hd : Lbar B C.U p = (2:ℝ) • B.e 0 p - L B C.U p := by
    rw [B.e_zero hp,Lbar,L,two_smul]
    abel
  have hl (i j : Fin 3) : slotEntry B B.kk i j p (Lbar B C.U p) =
      2 * slotEntry B B.kk i j p (B.e 0 p) - slotEntry B B.kk i j p (L B C.U p) := by
    rw [hd]
    exact (map_sub (slotMap B B.kk i j p) _ _).trans
      (congrArg (· - _) (map_smul (slotMap B B.kk i j p) _ _))
  have h₁ : arrayNorm (fun q : Fin 3 × Fin 3 => 2 * ∑ l, B.kk q.1 l p * B.kk l q.2 p) ≤
      2 * len (secondEntries B) p ^ 2 := by
    rw [arrayNorm_smul,abs_two,sq]
    exact mul_le_mul_of_nonneg_left (arrayNorm_contract (fun q : Fin 3 × Fin 3 =>
      B.kk q.1 q.2 p) fun q : Fin 3 × Fin 3 => B.kk q.1 q.2 p) zero_le_two
  have h₂ : arrayNorm (fun q : Fin 3 × Fin 3 => 2 * (B.n p)⁻¹ *
      B.entry (B.hess B.n) q.1 q.2 p) ≤ 4 * B.hessianLength B.n p := by
    have hh : B.hessianLength B.n p =
        arrayNorm fun q : Fin 3 × Fin 3 => B.entry (B.hess B.n) q.1 q.2 p :=
      (congrFun (B.hessianLength_eq hp.1) p.2).trans (B.hessian_len B.lapse_smooth hp.1 p.2)
    have hi' : 0 < (B.n p)⁻¹ := inv_pos.mpr hn
    rw [arrayNorm_smul,hh,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (arrayNorm_nonneg _)
  have h₃ : arrayNorm (fun q : Fin 3 × Fin 3 => slotEntry B B.kk q.1 q.2 p (L B C.U p)) ≤
      √(C.spatialSq v hs z) := by
    have h := C.second_derivative v hs hz 0
    rw [C.face_generator v hs hz,size_pair _ (P := fun q => slotEntry B B.kk q.1 q.2 p
      (L B C.U p)) (nablaE_two B hp _)] at h
    exact h
  rw [size_pair _ (P := fun q => 2 * (∑ l, B.kk q.1 l p * B.kk l q.2 p) -
    2 * (B.n p)⁻¹ * B.entry (B.hess B.n) q.1 q.2 p - slotEntry B B.kk q.1 q.2 p (L B C.U p))
      fun I => ?_]
  · exact (arrayNorm_three _ _ _).trans (add_le_add (add_le_add h₁ h₂) h₃)
  · rw [sub_apply,smul_apply,nablaE_two B hp,two_apply,electricForm_apply,hl,time_entry B hp,
      smul_eq_mul]
    simp only [comp_apply]
    ring

/-- The row `(∇^E_B k)(V,·)` on the frame `(V,e₁,e₂)`. -/
theorem incoming_row (hz : z ∈ D) (j : Fin 3) :
    |nablaE B.toFramed (fun y => two (B.product.k y)) (C.faceIn v z) (Lbar B C.U (C.faceIn v z))
      ![V B C.U (C.faceIn v z),C.screenTriple v hs z j]| ≤
        16 * C.curvatureSize v hs z + C.remainder v hs z := by
  have hr := (C.triple_size v hs hz _).trans_le (C.remainder_size v hs hz)
  have h := (entry_le _ (![0,j] : Fin 2 → Fin 3)).trans hr
  have he : C.screenTriple v hs z ∘ ![0,j] =
      ![V B C.U (C.faceIn v z),C.screenTriple v hs z j] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  rw [he,sub_apply,smul_apply,two_apply,electricForm_apply,smul_eq_mul] at h
  change |_ - 2 * electric B (C.faceIn v z) (V B C.U (C.faceIn v z)) (C.screenTriple v hs z j)| ≤
    _ at h
  have h' := C.electric_row v hs hz j
  rw [abs_le] at h h' ⊢
  exact ⟨by linarith only [h.1,h'.1],by linarith only [h.2,h'.2]⟩

/-- A row of k at a slice vector w is at most `|w||k|`, in each of the two slots. -/
theorem second_rows (hz : z ∈ D) (w : ChartSpace) (j : Fin 3) :
    |B.product.k (C.faceIn v z) w (C.screenTriple v hs z j)| ≤
      length B (C.faceIn v z) w * len (secondEntries B) (C.faceIn v z) ∧
    |B.product.k (C.faceIn v z) (C.screenTriple v hs z j) w| ≤
      length B (C.faceIn v z) w * len (secondEntries B) (C.faceIn v z) := by
  have hN := face_splitting C v hs hz
  have ho := C.screenTriple_ortho v hs hz
  have hw : length B (C.faceIn v z) w =
      arrayNorm fun i => B.g (C.faceIn v z) (C.screenTriple v hs z i) w := by
    rw [length,ho.square (by simp) (hN.symm z hz) w]
    rfl
  have hx := ho.expand (by simp) w
  have hP (P : Fin 3 → ℝ) (hP : arrayNorm P ≤ len (secondEntries B) (C.faceIn v z)) :
      |∑ i, B.g (C.faceIn v z) (C.screenTriple v hs z i) w * P i| ≤
        length B (C.faceIn v z) w * len (secondEntries B) (C.faceIn v z) := by
    rw [hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hP (arrayNorm_nonneg _))
    rw [arrayNorm,arrayNorm,← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  constructor
  · have h := hP (fun i => B.product.k (C.faceIn v z) (C.screenTriple v hs z i)
      (C.screenTriple v hs z j)) (by
        rw [← C.second_triple v hs hz]
        exact Lapse.arrayNorm_injective (φ := fun i : Fin 3 => (i,j))
          (fun a b h => (Prod.mk.inj h).1) fun p : Fin 3 × Fin 3 => B.product.k (C.faceIn v z)
            (C.screenTriple v hs z p.1) (C.screenTriple v hs z p.2))
    refine (congrArg abs ?_).trans_le h
    conv_lhs => rw [hx]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  · have h := hP (fun i => B.product.k (C.faceIn v z) (C.screenTriple v hs z j)
      (C.screenTriple v hs z i)) (by
        rw [← C.second_triple v hs hz]
        exact Lapse.arrayNorm_injective (φ := fun i : Fin 3 => (j,i))
          (fun a b h => (Prod.mk.inj h).2) fun p : Fin 3 × Fin 3 => B.product.k (C.faceIn v z)
            (C.screenTriple v hs z p.1) (C.screenTriple v hs z p.2))
    refine (congrArg abs ?_).trans_le h
    conv_lhs => rw [hx]
    simp only [map_sum,map_smul,smul_eq_mul]

/-! ## The two incoming derivatives -/

/-- The derivative `∇^P_B κ` over the slab. -/
def incomingKappa (p : ChartPoint) : ChartSpace [×1]→L[ℝ] ℝ :=
  C.nablaP (fun y => one (C.kappa y)) p (Lbar B C.U p)

/-- The derivative `Bδ` over the slab. -/
def incomingDelta (p : ChartPoint) : ℝ :=
  fderivWithin ℝ C.delta (Lapse.slab S) p (Lbar B C.U p)

/-- The size `|w_B||k|`, where `w_B` is dual to `2ζ-κ-a_P`. -/
def incomingProduct (z : Base) : ℝ :=
  (2 * (𝓗).length (C.faceField v fun p => one (C.zeta p)) z + C.fieldSize v z) *
    len (secondEntries B) (C.faceIn v z)

/-- The bound for both incoming derivatives. -/
def incomingSize (z : Base) : ℝ :=
  16 * C.curvatureSize v hs z + C.remainder v hs z + 2 * C.incomingProduct v hs z

theorem incoming_product (hz : z ∈ D) :
    length B (C.faceIn v z) (turn C (C.faceIn v z) (Lbar B C.U (C.faceIn v z))) *
      len (secondEntries B) (C.faceIn v z) ≤ C.incomingProduct v hs z :=
  mul_le_mul_of_nonneg_right (C.incoming_turn_length v hs hz) (len_nonneg _ _)

theorem incomingDelta_le (hz : z ∈ D) :
    |C.incomingDelta (C.faceIn v z)| ≤ C.incomingSize v hs z := by
  have h₀ := C.incoming_product v hs hz
  have h₁ := C.incoming_row v hs hz 0
  obtain ⟨h₂,h₃⟩ := C.second_rows v hs hz
    (turn C (C.faceIn v z) (Lbar B C.U (C.faceIn v z))) 0
  have he : C.screenTriple v hs z 0 = V B C.U (C.faceIn v z) := rfl
  rw [he] at h₁ h₂ h₃
  rw [incomingDelta,C.delta_derivative (C.face_mem v hs hz),incomingSize]
  refine (abs_add_le _ _).trans (add_le_add h₁ ((abs_add_le _ _).trans ?_))
  linarith only [h₀,h₂,h₃]

theorem incomingKappa_le (hz : z ∈ D) :
    (𝓗).length (C.faceField v C.incomingKappa) z ≤ 2 * C.incomingSize v hs z := by
  have h₀ := C.incoming_product v hs hz
  have hN := face_splitting C v hs hz
  set w := turn C (C.faceIn v z) (Lbar B C.U (C.faceIn v z))
  have hk := len_nonneg (secondEntries B) (C.faceIn v z)
  have h (a : Fin 2) : |C.incomingKappa (C.faceIn v z) fun _ => screenFrame C v hs z a| ≤
      C.incomingSize v hs z := by
    have h₁ := C.incoming_row v hs hz a.succ
    have h₂ := (C.second_rows v hs hz w a.succ).1
    have he : C.screenTriple v hs z a.succ = screenFrame C v hs z a := rfl
    rw [he] at h₁ h₂
    have h₃ : |B.g (C.faceIn v z) w (screenFrame C v hs z a) * C.delta (C.faceIn v z)| ≤
        length B (C.faceIn v z) w * len (secondEntries B) (C.faceIn v z) := by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
      · rw [length,(C.screenTriple_ortho v hs hz).square (by simp) (hN.symm z hz) w,
          hN.symm z hz]
        exact entry_le (fun i => B.g (C.faceIn v z) (C.screenTriple v hs z i) w) a.succ
      · rw [← C.second_triple v hs hz]
        exact entry_le (fun p : Fin 3 × Fin 3 => B.product.k (C.faceIn v z)
          (C.screenTriple v hs z p.1) (C.screenTriple v hs z p.2)) (0,0)
    rw [incomingKappa,C.kappa_derivative (C.face_mem v hs hz)
      ((screenFrame_pair C v hs hz).normal a),incomingSize]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add h₁ h₂)) h₃).trans ?_)
    linarith only [h₀]
  have hn : 0 ≤ C.incomingSize v hs z := (abs_nonneg _).trans (h 0)
  rw [rankOne_length v hs hz,arrayNorm,Fin.sum_univ_two]
  refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
  have h₁ := sq_le_sq' (neg_le_of_abs_le (h 0)) (le_of_abs_le (h 0))
  have h₂ := sq_le_sq' (neg_le_of_abs_le (h 1)) (le_of_abs_le (h 1))
  nlinarith only [h₁,h₂,sq_nonneg (C.incomingSize v hs z)]

end Charts
end Curvature.Optical.FixedFace
