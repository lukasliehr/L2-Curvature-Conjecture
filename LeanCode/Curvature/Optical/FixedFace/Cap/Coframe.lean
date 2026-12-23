import Curvature.Optical.FixedFace.ProjectedPointwise

/-!
# The adapted coframe and its slice derivatives

For `st:fd109-1:energy-initial`. The covectors `θ^i = g(e_i,·)` of the adapted spatial frame and
their products are smooth on the closed slab, and k and `a^♭` are their combinations with the
entries `k_ij` and `a_i`. The derivative `∇^E` rotates the coframe by the spatial block of A. In a
unit slice direction it is therefore at most `|A|` for a covector and `2|A|` for a product.
-/

open Function Module Set
open scoped ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open DivCurl (arrayNorm arrayNorm_add arrayNorm_nonneg arrayNorm_product arrayNorm_sq)
open Lapse (arrayNorm_injective arrayNorm_vector)
open Lapse.Framed (len len_nonneg)
open Projection (Ortho nablaE size)

variable {S Λ η : ℝ} (B : Lapse.Data S Λ η) {p : ChartPoint}

/-- The covector `θ^i = g(e_i,·)`. -/
def coframe (i : Fin 3) (p : ChartPoint) : ChartSpace →L[ℝ] ℝ := B.g p (slotFrame B p i)

/-- The product `θ^i ⊗ θ^j`. -/
def coframePair (q : Fin 3 × Fin 3) (p : ChartPoint) : Form ChartSpace :=
  (coframe B q.1 p).smulRight (coframe B q.2 p)

theorem coframePair_apply (q : Fin 3 × Fin 3) (p : ChartPoint) (v w : ChartSpace) :
    coframePair B q p v w = coframe B q.1 p v * coframe B q.2 p w := rfl

theorem coframe_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (coframe B i) (Lapse.slab S) :=
  (Lapse.Framed.regular B.smooth_g).clm_apply (slotFrame_smooth B i)

theorem coframePair_smooth (q : Fin 3 × Fin 3) :
    ContDiffOn ℝ ∞ (coframePair B q) (Lapse.slab S) :=
  (coframe_smooth B q.1).smulRight (coframe_smooth B q.2)

theorem coframe_slot (hp : p ∈ Lapse.slab S) (i j : Fin 3) :
    coframe B i p (slotFrame B p j) = if i = j then 1 else 0 := slotFrame_ortho B hp i j

private theorem slot_expand (hp : p ∈ Lapse.slab S) (v : ChartSpace) :
    v = ∑ i, coframe B i p v • slotFrame B p i := (slotFrame_ortho B hp).expand (by simp) v

/-- The acceleration in the coframe. -/
theorem acceleration_coframe (hp : p ∈ Lapse.slab S) :
    acceleration B p = ∑ i, B.aa i p • coframe B i p := by
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [slot_expand B hp v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans
    (congrArg (· * _) (acceleration_entry B hp i))

/-- The second form in the coframe. -/
theorem second_coframe (hp : p ∈ Lapse.slab S) :
    B.product.k p = ∑ q, secondEntries B q p • coframePair B q p := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  conv_lhs => rw [slot_expand B hp v,slot_expand B hp w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,coframePair_apply,
    Fintype.sum_prod_type,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show B.product.k p (slotFrame B p i) (slotFrame B p j) = secondEntries B (i,j) p from
    second_entry B p i j]
  ring

/-! ## The lengths -/

theorem coframe_length (hp : p ∈ Lapse.slab S) (i : Fin 3) :
    size (slotFrame B p) (one (coframe B i p)) = 1 := by
  rw [size_single _ (P := fun j => if i = j then (1:ℝ) else 0) fun I => coframe_slot B hp i (I 0)]
  simp [arrayNorm]

theorem coframePair_length (hp : p ∈ Lapse.slab S) (q : Fin 3 × Fin 3) :
    size (slotFrame B p) (two (coframePair B q p)) = 1 := by
  rw [size_pair _ (P := fun r => (if q.1 = r.1 then (1:ℝ) else 0) * if q.2 = r.2 then 1 else 0)
    fun I => congrArg₂ (· * ·) (coframe_slot B hp q.1 (I 0)) (coframe_slot B hp q.2 (I 1)),
    arrayNorm_product (fun i => if q.1 = i then (1:ℝ) else 0) fun j => if q.2 = j then (1:ℝ) else 0]
  simp [arrayNorm]

/-! ## The derivatives -/

private theorem frame_diff (hp : p ∈ Lapse.slab S) (i : Fin 3) :
    DifferentiableWithinAt ℝ (fun y => slotFrame B y i) (Lapse.slab S) p :=
  (slotFrame_smooth B i p hp).differentiableWithinAt (by simp)

theorem coframe_rotation (hp : p ∈ Lapse.slab S) (X : ChartPoint) (i j : Fin 3) :
    coframe B i p (B.derivative (fun y => (0,slotFrame B y j)) p X).2 =
      B.Aform p X i.succ j.succ := by
  rw [frame_vec B hp]
  simp only [map_sum,map_smul,smul_eq_mul,coframe_slot B hp,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem coframe_derivative (hp : p ∈ Lapse.slab S) (X : ChartPoint) (i : Fin 3)
    (I : Fin 1 → Fin 3) : nablaE B.toFramed (fun z => one (coframe B i z)) p X
      (slotFrame B p ∘ I) = -B.Aform p X i.succ (I 0).succ := by
  have hR : ContDiffOn ℝ ∞ (fun z => one (coframe B i z)) (Lapse.slab S) :=
    Projection.one_smooth (coframe_smooth B i)
  have h := nablaE_rule B hp ((hR p hp).differentiableWithinAt (by simp))
    (Y := fun a y => slotFrame B y (I a)) (fun a => frame_diff B hp (I a)) X
  have hv {y : ChartPoint} (hy : y ∈ Lapse.slab S) : one (coframe B i y)
      (fun a => slotFrame B y (I a)) = if i = I 0 then 1 else 0 := coframe_slot B hy i (I 0)
  have he : fderivWithin ℝ (fun y => one (coframe B i y) fun a => slotFrame B y (I a))
      (Lapse.slab S) p = 0 := by
    rw [fderivWithin_congr (fun y hy => hv hy) (hv hp),fderivWithin_const_apply]
  have h₀ : one (coframe B i p) (update (fun a => slotFrame B p (I a)) 0
      (B.derivative (fun y => (0,slotFrame B y (I 0))) p X).2) =
        B.Aform p X i.succ (I 0).succ := by
    rw [one_apply,update_self,coframe_rotation B hp]
  rw [he,zero_apply,Fin.sum_univ_one,h₀] at h
  change nablaE B.toFramed (fun z => one (coframe B i z)) p X (fun a => slotFrame B p (I a)) = _
  linarith only [h]

theorem coframePair_derivative (hp : p ∈ Lapse.slab S) (X : ChartPoint) (q : Fin 3 × Fin 3)
    (I : Fin 2 → Fin 3) : nablaE B.toFramed (fun z => two (coframePair B q z)) p X
      (slotFrame B p ∘ I) = -(B.Aform p X q.1.succ (I 0).succ * if q.2 = I 1 then 1 else 0) +
        -((if q.1 = I 0 then 1 else 0) * B.Aform p X q.2.succ (I 1).succ) := by
  have hR : ContDiffOn ℝ ∞ (fun z => two (coframePair B q z)) (Lapse.slab S) :=
    Projection.two_smooth (coframePair_smooth B q)
  have h := nablaE_rule B hp ((hR p hp).differentiableWithinAt (by simp))
    (Y := fun a y => slotFrame B y (I a)) (fun a => frame_diff B hp (I a)) X
  have hv {y : ChartPoint} (hy : y ∈ Lapse.slab S) : two (coframePair B q y)
      (fun a => slotFrame B y (I a)) = (if q.1 = I 0 then 1 else 0) * if q.2 = I 1 then 1 else 0 :=
    congrArg₂ (· * ·) (coframe_slot B hy q.1 (I 0)) (coframe_slot B hy q.2 (I 1))
  have he : fderivWithin ℝ (fun y => two (coframePair B q y) fun a => slotFrame B y (I a))
      (Lapse.slab S) p = 0 := by
    rw [fderivWithin_congr (fun y hy => hv hy) (hv hp),fderivWithin_const_apply]
  have h₀ : two (coframePair B q p) (update (fun a => slotFrame B p (I a)) 0
      (B.derivative (fun y => (0,slotFrame B y (I 0))) p X).2) =
        B.Aform p X q.1.succ (I 0).succ * if q.2 = I 1 then 1 else 0 := by
    rw [two_apply,update_self,update_of_ne (by simp),coframePair_apply,coframe_rotation B hp,
      coframe_slot B hp]
  have h₁ : two (coframePair B q p) (update (fun a => slotFrame B p (I a)) 1
      (B.derivative (fun y => (0,slotFrame B y (I 1))) p X).2) =
        (if q.1 = I 0 then 1 else 0) * B.Aform p X q.2.succ (I 1).succ := by
    rw [two_apply,update_self,update_of_ne (by simp),coframePair_apply,coframe_rotation B hp,
      coframe_slot B hp]
  rw [he,zero_apply,Fin.sum_univ_two,h₀,h₁] at h
  change nablaE B.toFramed (fun z => two (coframePair B q z)) p X
    (fun a => slotFrame B p (I a)) = _
  linarith only [h]

/-- A row of the spatial block of A in a slice direction of length at most one. -/
theorem rotation_row {x : Fin 3 → ℝ} (hx : arrayNorm x ≤ 1) (i : Fin 3) :
    arrayNorm (fun j : Fin 3 => B.Aform p (∑ l, x l • B.e l.succ p) i.succ j.succ) ≤
      len B.spatial p := by
  have he (j : Fin 3) : B.Aform p (∑ l, x l • B.e l.succ p) i.succ j.succ =
      ∑ l, B.spatial (l,i.succ,j.succ) p * x l := by
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simp only [he]
  refine (arrayNorm_vector (fun r : Fin 3 × Fin 3 => B.spatial (r.2,i.succ,r.1.succ) p) x).trans ?_
  refine (mul_le_of_le_one_right (arrayNorm_nonneg _) hx).trans ?_
  refine arrayNorm_injective (φ := fun r : Fin 3 × Fin 3 => (r.2,i.succ,r.1.succ))
    (fun r r' h => ?_) fun k => B.spatial k p
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj h₂).2) h₁

theorem coframe_size (hp : p ∈ Lapse.slab S) {x : Fin 3 → ℝ} (hx : arrayNorm x ≤ 1) (i : Fin 3) :
    size (slotFrame B p) (nablaE B.toFramed (fun z => one (coframe B i z)) p
      (∑ l, x l • B.e l.succ p)) ≤ len B.spatial p := by
  rw [size_single _ (P := fun j => -B.Aform p (∑ l, x l • B.e l.succ p) i.succ j.succ)
    (coframe_derivative B hp _ i),Lapse.arrayNorm_neg]
  exact rotation_row B hx i

theorem coframePair_size (hp : p ∈ Lapse.slab S) {x : Fin 3 → ℝ} (hx : arrayNorm x ≤ 1)
    (q : Fin 3 × Fin 3) : size (slotFrame B p) (nablaE B.toFramed
      (fun z => two (coframePair B q z)) p (∑ l, x l • B.e l.succ p)) ≤ 2 * len B.spatial p := by
  have hu (i : Fin 3) : arrayNorm (fun j => if i = j then (1:ℝ) else 0) = 1 := by simp [arrayNorm]
  let u (i j : Fin 3) : ℝ := if i = j then 1 else 0
  let R (i j : Fin 3) : ℝ := B.Aform p (∑ l, x l • B.e l.succ p) i.succ j.succ
  rw [size_pair _ (P := (fun r => -(R q.1 r.1 * u q.2 r.2)) + fun r => -(u q.1 r.1 * R q.2 r.2))
    (coframePair_derivative B hp _ q),two_mul]
  refine (arrayNorm_add _ _).trans (add_le_add ?_ ?_)
  · rw [Lapse.arrayNorm_neg,arrayNorm_product (R q.1) (u q.2),hu,mul_one]
    exact rotation_row B hx q.1
  · rw [Lapse.arrayNorm_neg,arrayNorm_product (u q.1) (R q.2),hu,one_mul]
    exact rotation_row B hx q.2

end Curvature.Optical.FixedFace
