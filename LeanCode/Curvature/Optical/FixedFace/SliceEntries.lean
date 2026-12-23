import Curvature.Optical.FixedFace.Current.Adapted
import Curvature.Optical.FixedFace.Current.HalfLeaf
import Curvature.Optical.FixedFace.Entry
import Curvature.Optical.FixedFace.Fields
import Curvature.Optical.Lapse.Bounds.Traces

/-!
# The derivatives of k and of the acceleration in the adapted frame

For `st:fd109-1:energy-projections`. The entries of `∇^E_X k` and `∇^E_X a^♭` in the adapted
spatial frame are frame derivatives corrected by the spatial connection entries. The provisional
lapse commutator gives `(∇^E_T a^♭)_i = n⁻¹ e_i(Tn) + k_i^j a_j`, and differentiating `n⁻¹ d_Σ n`
gives `∇^E_Σ a^♭ = n⁻¹ ∇²n - a^♭ ⊗ a^♭`.
-/

open Filter Function Module Set
open scoped ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one two one_apply two_apply)
open Bel (ChartPoint ChartSpace)
open DivCurl (arrayNorm arrayNorm_add arrayNorm_nonneg arrayNorm_sq)
open Lapse (arrayNorm_smul arrayNorm_vector arrayNorm_two arrayNorm_sum)
open Lapse.Framed (len len_nonneg)
open Projection (Ortho nablaE size)

variable {S Λ η : ℝ} (B : Lapse.Data S Λ η) {p : ChartPoint}

/-- The adapted spatial frame as a triple of slice vectors. -/
def slotFrame (p : ChartPoint) (i : Fin 3) : ChartSpace := (B.e i.succ p).2

theorem slotFrame_ortho (hp : p ∈ Lapse.slab S) : Ortho (B.g p) (slotFrame B p) :=
  fun i j => Charts.frame_metric hp i j

theorem slotFrame_smooth (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => slotFrame B y i) (Lapse.slab S) := (B.e_smooth i.succ).snd

/-- The slice derivative of a frame vector. -/
theorem frame_vec (hp : p ∈ Lapse.slab S) (X : ChartPoint) (i : Fin 3) :
    (B.derivative (fun y => (0,slotFrame B y i)) p X).2 =
      ∑ m : Fin 3, B.Aform p X m.succ i.succ • slotFrame B p m := by
  have h : B.derivative (fun y => (0,slotFrame B y i)) p = B.derivative (B.e i.succ) p := by
    have he : EqOn (fun y => (0,slotFrame B y i)) (B.e i.succ) (Lapse.slab S) :=
      fun y hy => (B.e_succ hy i).symm
    rw [Lapse.Fields.derivative,Lapse.Fields.derivative,fderivWithin_congr he (he hp),
      show ((0:ℝ),slotFrame B p i) = B.e i.succ p from he hp]
  rw [h,B.tangential hp]
  rfl

/-- The entries of `∇^E_X k`. -/
theorem nablaE_two (hp : p ∈ Lapse.slab S) (X : ChartPoint) (I : Fin 2 → Fin 3) :
    nablaE B.toFramed (fun z => two (B.product.k z)) p X (slotFrame B p ∘ I) =
      slotEntry B B.kk (I 0) (I 1) p X := by
  have hR : ContDiffOn ℝ ∞ (fun z => two (B.product.k z)) (Lapse.slab S) :=
    Projection.two_smooth B.second_smooth
  have h := nablaE_rule B hp ((hR p hp).differentiableWithinAt (by simp))
    (Y := fun a y => slotFrame B y (I a))
    (fun a => (slotFrame_smooth B (I a) p hp).differentiableWithinAt (by simp)) X
  have he : (fun y => two (B.product.k y) fun a => slotFrame B y (I a)) = B.kk (I 0) (I 1) :=
    funext fun y => second_entry B y (I 0) (I 1)
  rw [he,Fin.sum_univ_two] at h
  have h₀ : two (B.product.k p) (update (fun a => slotFrame B p (I a)) 0
      (B.derivative (fun y => (0,slotFrame B y (I 0))) p X).2) =
        ∑ m : Fin 3, B.Aform p X m.succ (I 0).succ * B.kk m (I 1) p := by
    rw [two_apply,update_self,update_of_ne (by simp),frame_vec B hp]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => congrArg _ (second_entry B p m (I 1))
  have h₁ : two (B.product.k p) (update (fun a => slotFrame B p (I a)) 1
      (B.derivative (fun y => (0,slotFrame B y (I 1))) p X).2) =
        ∑ m : Fin 3, B.Aform p X m.succ (I 1).succ * B.kk (I 0) m p := by
    rw [two_apply,update_self,update_of_ne (by simp),frame_vec B hp]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => congrArg _ (second_entry B p (I 0) m)
  rw [h₀,h₁] at h
  rw [slotEntry]
  change nablaE B.toFramed (fun z => two (B.product.k z)) p X (fun a => slotFrame B p (I a)) = _
  linarith only [h]

/-- The entries of `∇^E_X a^♭`. -/
def logEntry (i : Fin 3) (p X : ChartPoint) : ℝ :=
  fderivWithin ℝ (B.aa i) (Lapse.slab S) p X - ∑ m : Fin 3, B.Aform p X m.succ i.succ * B.aa m p

theorem nablaE_one (hp : p ∈ Lapse.slab S) (X : ChartPoint) (I : Fin 1 → Fin 3) :
    nablaE B.toFramed (fun z => one (acceleration B z)) p X (slotFrame B p ∘ I) =
      logEntry B (I 0) p X := by
  have hR : ContDiffOn ℝ ∞ (fun z => one (acceleration B z)) (Lapse.slab S) :=
    Projection.one_smooth (acceleration_smooth B)
  have h := nablaE_rule B hp ((hR p hp).differentiableWithinAt (by simp))
    (Y := fun a y => slotFrame B y (I a))
    (fun a => (slotFrame_smooth B (I a) p hp).differentiableWithinAt (by simp)) X
  have he : fderivWithin ℝ (fun y => one (acceleration B y) fun a => slotFrame B y (I a))
      (Lapse.slab S) p = fderivWithin ℝ (B.aa (I 0)) (Lapse.slab S) p :=
    fderivWithin_congr (fun y hy => acceleration_entry B hy (I 0)) (acceleration_entry B hp (I 0))
  rw [he,Fin.sum_univ_one] at h
  have h₀ : one (acceleration B p) (update (fun a => slotFrame B p (I a)) 0
      (B.derivative (fun y => (0,slotFrame B y (I 0))) p X).2) =
        ∑ m : Fin 3, B.Aform p X m.succ (I 0).succ * B.aa m p := by
    rw [one_apply,update_self,frame_vec B hp]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => congrArg _ (acceleration_entry B hp m)
  rw [h₀] at h
  rw [logEntry]
  change nablaE B.toFramed (fun z => one (acceleration B z)) p X
    (fun a => slotFrame B p (I a)) = _
  linarith only [h]

theorem logEntry_linear (i : Fin 3) (p X Y : ChartPoint) (c : ℝ) :
    logEntry B i p (c • X + Y) = c * logEntry B i p X + logEntry B i p Y := by
  simp only [logEntry,map_add,map_smul,smul_eq_mul,Matrix.add_apply,Matrix.smul_apply,add_mul,
    Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  ring

theorem logEntry_sum (i : Fin 3) (p : ChartPoint) (x : Fin 3 → ℝ) (Y : Fin 3 → ChartPoint) :
    logEntry B i p (∑ l, x l • Y l) = ∑ l, x l * logEntry B i p (Y l) := by
  have h₀ : logEntry B i p 0 = 0 := by
    have h := logEntry_linear B i p 0 0 1
    rw [smul_zero,add_zero,one_mul] at h
    linarith
  have h (l) : logEntry B i p (x l • Y l) = x l * logEntry B i p (Y l) := by
    have h := logEntry_linear B i p (Y l) 0 (x l)
    rwa [add_zero,h₀,add_zero] at h
  have ha (X Y : ChartPoint) : logEntry B i p (X + Y) = logEntry B i p X + logEntry B i p Y := by
    have h := logEntry_linear B i p X Y 1
    rwa [one_smul,one_mul] at h
  simp only [Fin.sum_univ_three,ha,h]

/-- The time derivative: `(∇^E_T a^♭)_i = n⁻¹ e_i(Tn) + k_i^j a_j`. -/
theorem log_time (hp : p ∈ Lapse.slab S) (i : Fin 3) : logEntry B i p (B.e 0 p) =
    (B.n p)⁻¹ * B.ds (B.dT B.n) i p + ∑ j, B.kk i j p * B.aa j p := by
  have hn := (B.n_pos hp).ne'
  have h := B.lapse_mixed hp i
  have ht : fderivWithin ℝ (B.aa i) (Lapse.slab S) p (B.e 0 p) = B.dT (B.aa i) p := by
    rw [B.e_zero hp]
    rfl
  have hA (m : Fin 3) : B.Aform p (B.e 0 p) m.succ i.succ = B.A 0 p m.succ i.succ := rfl
  simp only [Lapse.Framed.CC,add_mul,Finset.sum_add_distrib] at h
  rw [logEntry,ht,h,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  simp only [hA]
  ring

/-- The slice derivative: `∇^E_Σ a^♭ = n⁻¹ ∇²n - a^♭ ⊗ a^♭`. -/
theorem log_space (hp : p ∈ Lapse.slab S) (l i : Fin 3) : logEntry B i p (B.e l.succ p) =
    (B.n p)⁻¹ * B.entry (B.hess B.n) l i p - B.aa l p * B.aa i p := by
  have hn := (B.n_pos hp).ne'
  have hd := ((B.lapse_smooth.differentiableOn (by simp) p hp).hasFDerivWithinAt).mul
    (((B.aa_smooth i).differentiableOn (by simp) p hp).hasFDerivWithinAt)
  have he : EqOn (B.ds B.n i) (fun y => B.n y * B.aa i y) (Lapse.slab S) :=
    fun _ hy => B.ds_lapse hy i
  have h₁ : B.ds (B.ds B.n i) l p =
      B.n p * B.ds (B.aa i) l p + B.aa i p * B.ds B.n l p := by
    have h := (fderivWithin_congr (𝕜 := ℝ) he (he hp)).trans (hd.fderivWithin (B.unique p hp))
    exact DFunLike.congr_fun h (B.e l.succ p)
  have hA (m : Fin 3) : B.Aform p (B.e l.succ p) m.succ i.succ = B.A l.succ p m.succ i.succ := rfl
  have h₂ : ∑ m : Fin 3, B.A l.succ p m.succ i.succ * (B.n p * B.aa m p) =
      B.n p * ∑ m : Fin 3, B.A l.succ p m.succ i.succ * B.aa m p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [B.hess_entry B.lapse_smooth hp,h₁]
  simp only [B.ds_lapse hp]
  rw [h₂,logEntry]
  simp only [hA]
  change B.ds (B.aa i) l p - _ = _
  field_simp
  ring

/-- The derivative of `a^♭` in a direction `cT + x` with `|c|,|x| ≤ 1`. -/
theorem log_size (hp : p ∈ Lapse.slab S) {c : ℝ} (hc : |c| ≤ 1) {x : Fin 3 → ℝ}
    (hx : arrayNorm x ≤ 1) :
    arrayNorm (fun i => logEntry B i p (c • B.e 0 p + ∑ l, x l • B.e l.succ p)) ≤
      2 * B.gradientLength (B.dT B.n) p + 2 * B.hessianLength B.n p +
        (len (secondEntries B) p * len B.aa p + len B.aa p ^ 2) := by
  have hn := B.n_pos hp
  have hi : (B.n p)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hn two_pos,← one_div]
    exact (B.lapse p hp).1
  have hg : B.gradientLength (B.dT B.n) p = arrayNorm fun i => B.ds (B.dT B.n) i p :=
    (congrFun (B.gradientLength_eq hp.1) p.2).trans
      (B.differential_len (B.dT_smooth B.lapse_smooth) hp.1 p.2)
  have hh : B.hessianLength B.n p =
      arrayNorm fun q : Fin 3 × Fin 3 => B.entry (B.hess B.n) q.1 q.2 p :=
    (congrFun (B.hessianLength_eq hp.1) p.2).trans (B.hessian_len B.lapse_smooth hp.1 p.2)
  have hτ : arrayNorm (fun i => logEntry B i p (B.e 0 p)) ≤
      2 * B.gradientLength (B.dT B.n) p + len (secondEntries B) p * len B.aa p := by
    simp only [log_time B hp]
    refine (arrayNorm_sum _ _).trans (add_le_add ?_ ?_)
    · rw [arrayNorm_smul,abs_of_pos (inv_pos.mpr hn),hg]
      exact mul_le_mul_of_nonneg_right hi (arrayNorm_nonneg _)
    · exact arrayNorm_vector (fun q : Fin 3 × Fin 3 => B.kk q.1 q.2 p) fun j => B.aa j p
  have hσ : arrayNorm (fun q : Fin 3 × Fin 3 => logEntry B q.1 p (B.e q.2.succ p)) ≤
      2 * B.hessianLength B.n p + len B.aa p ^ 2 := by
    simp only [log_space B hp]
    refine (arrayNorm_two _ _).trans (add_le_add ?_ ?_)
    · rw [arrayNorm_smul,abs_of_pos (inv_pos.mpr hn),hh]
      refine mul_le_mul hi (le_of_eq ?_) (arrayNorm_nonneg _) zero_le_two
      exact DivCurl.arrayNorm_reindex (Equiv.prodComm (Fin 3) (Fin 3))
        fun q : Fin 3 × Fin 3 => B.entry (B.hess B.n) q.1 q.2 p
    · refine le_of_eq ?_
      have h := DivCurl.arrayNorm_product (fun i => B.aa i p) fun j => B.aa j p
      rw [sq]
      refine Eq.trans ?_ h
      exact congrArg arrayNorm (funext fun q => mul_comm _ _)
  simp only [logEntry_linear,logEntry_sum]
  refine (arrayNorm_sum _ _).trans ?_
  have h₁ : arrayNorm (fun i => c * logEntry B i p (B.e 0 p)) ≤
      arrayNorm fun i => logEntry B i p (B.e 0 p) := by
    rw [arrayNorm_smul]
    exact mul_le_of_le_one_left (arrayNorm_nonneg _) hc
  have h₂ : arrayNorm (fun i => ∑ l, x l * logEntry B i p (B.e l.succ p)) ≤
      arrayNorm fun q : Fin 3 × Fin 3 => logEntry B q.1 p (B.e q.2.succ p) := by
    have h := arrayNorm_vector (fun q : Fin 3 × Fin 3 => logEntry B q.1 p (B.e q.2.succ p)) x
    refine (le_of_eq ?_).trans (h.trans (mul_le_of_le_one_right (arrayNorm_nonneg _) hx))
    exact congrArg arrayNorm (funext fun i => Finset.sum_congr rfl fun l _ => mul_comm _ _)
  linarith only [h₁,h₂,hτ,hσ]

end Curvature.Optical.FixedFace
