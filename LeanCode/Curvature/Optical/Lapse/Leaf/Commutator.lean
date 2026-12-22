import Curvature.Optical.Lapse.Leaf.Hessian

/-!
# Mixed lapse derivatives in the adapted frame

Lemma `st:fd109-1:lapse-commutator`. The entries `a_i = (A_0)^i_0` are the frame derivatives of
`log n`, and the bracket of T with a spatial frame vector has the entries a and `C = k + q`. This
gives the frame derivatives and the leaf Hessian of `Tn` on the closed slab, the caps included.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Data

open Bel (ChartPoint ChartSpace)
open Connection (sign)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {z : ChartPoint} {f : ChartPoint → ℝ}

/-- The derivative along the unit normal. -/
def dT (f : ChartPoint → ℝ) (z : ChartPoint) : ℝ := fderivWithin ℝ f (slab s) z (B.T z)

/-- The acceleration entries `a_i = (A_0)^i_0`. -/
def aa (i : Fin 3) (z : ChartPoint) : ℝ := B.A 0 z i.succ 0

/-- The bracket entries `C_i^j = k_ij + (A_0)^j_i`. -/
def CC (i j : Fin 3) (z : ChartPoint) : ℝ := B.kk i j z + B.A 0 z j.succ i.succ

theorem T_smooth : ContDiffOn ℝ ∞ B.T (slab s) :=
  (B.e_smooth 0).congr fun _ hz => (B.e_zero hz).symm

theorem dT_smooth (hf : ContDiffOn ℝ ∞ f (slab s)) : ContDiffOn ℝ ∞ (B.dT f) (slab s) :=
  (hf.fderivWithin B.unique (by simp)).clm_apply B.T_smooth

theorem aa_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (B.aa i) (slab s) := B.A_smooth _ _ _

theorem kk_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (B.kk i j) (slab s) :=
  B.kk_eq_entry ▸ B.entry_smooth B.second_smooth i j

theorem CC_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (B.CC i j) (slab s) :=
  (B.kk_smooth i j).add (B.A_smooth _ _ _)

/-- The bracket of the normal and a spatial frame vector as a combination of the frame. -/
theorem bracket_frame (hz : z ∈ slab s) (i : Fin 3) :
    fderivWithin ℝ (B.e i.succ) (slab s) z (B.T z) - fderivWithin ℝ B.T (slab s) z (B.e i.succ z) =
      B.aa i z • B.T z + ∑ j : Fin 3, B.CC i j z • B.e j.succ z := by
  have h₀ := B.e_zero hz
  have hT : fderivWithin ℝ B.T (slab s) z = fderivWithin ℝ (B.e 0) (slab s) z :=
    (fderivWithin_congr B.e_zero h₀).symm
  have h₁ : fderivWithin ℝ (B.e i.succ) (slab s) z (B.T z) -
      fderivWithin ℝ B.T (slab s) z (B.e i.succ z) =
        B.derivative (B.e i.succ) z (B.e 0 z) - B.derivative (B.e 0) z (B.e i.succ z) := by
    have hs : B.Γ z (B.e 0 z) (B.e i.succ z) = B.Γ z (B.e i.succ z) (B.e 0 z) :=
      AngularGeometry.LocalMetric.Γ_symm (P := B.localMetric) (B.mem_R hz) _ _
    rw [hT,← h₀]
    change _ = (_ + B.Γ z (B.e 0 z) (B.e i.succ z)) - (_ + B.Γ z (B.e i.succ z) (B.e 0 z))
    rw [hs]
    abel
  have h₂ : B.Aform z (B.e i.succ z) 0 0 = 0 := by
    have h := B.Aform_skew hz (B.e i.succ z) 0 0
    rw [Connection.sign_zero] at h
    linarith only [h]
  have h₃ : B.Aform z (B.e 0 z) 0 i.succ = B.aa i z := by
    have h := B.Aform_skew hz (B.e 0 z) 0 i.succ
    rw [Connection.sign_zero,Connection.sign_succ] at h
    change _ = B.Aform z (B.e 0 z) i.succ 0
    linarith only [h]
  have h₄ (j : Fin 3) : B.Aform z (B.e i.succ z) j.succ 0 = -B.kk i j z := by
    have h := B.Aform_skew hz (B.e i.succ z) 0 j.succ
    rw [Connection.sign_zero,Connection.sign_succ] at h
    have hk : B.kk i j z = -B.Aform z (B.e i.succ z) 0 j.succ := B.kk_eq hz i j
    linarith only [h,hk]
  have h₅ : B.derivative (B.e i.succ) z (B.e 0 z) =
      B.aa i z • B.T z + ∑ j : Fin 3, B.A 0 z j.succ i.succ • B.e j.succ z := by
    refine ((B.derivative_frame z _ _).trans (Fin.sum_univ_succ _)).trans ?_
    exact congrArg₂ (· + ·) (congrArg₂ (· • ·) h₃ h₀) rfl
  have h₆ : B.derivative (B.e 0) z (B.e i.succ z) = ∑ j : Fin 3, (-B.kk i j z) • B.e j.succ z := by
    rw [B.derivative_frame,Fin.sum_univ_succ,h₂,zero_smul,zero_add]
    exact Finset.sum_congr rfl fun j _ => by rw [h₄]
  rw [h₁,h₅,h₆,add_sub_assoc,← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [← sub_smul,CC,sub_neg_eq_add,add_comm (B.kk i j z)]

/-- The commutator of the normal and a spatial frame derivative on functions. -/
theorem bracket (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) (i : Fin 3) :
    B.dT (B.ds f i) z - B.ds (B.dT f) i z =
      B.aa i z * B.dT f z + ∑ j : Fin 3, B.CC i j z * B.ds f j z := by
  have hd := (((hf.fderivWithin B.unique (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).differentiableOn
    (by simp)) z hz).hasFDerivWithinAt
  have h₁ := (hd.clm_apply (((B.e_smooth i.succ).differentiableOn
    (by simp) z hz).hasFDerivWithinAt)).fderivWithin (B.unique z hz)
  have h₂ := (hd.clm_apply ((B.T_smooth.differentiableOn
    (by simp) z hz).hasFDerivWithinAt)).fderivWithin (B.unique z hz)
  have h₃ : fderivWithin ℝ (fderivWithin ℝ f (slab s)) (slab s) z (B.T z) (B.e i.succ z) =
      fderivWithin ℝ (fderivWithin ℝ f (slab s)) (slab s) z (B.e i.succ z) (B.T z) := by
    refine (hf z hz).isSymmSndFDerivWithinAt
      (by simpa using (WithTop.coe_le_coe.mpr le_top : ((2:ℕ∞) : WithTop ℕ∞) ≤ ∞)) B.unique
        (B.localMetric.dense hz) hz _ _
  have h₄ : B.dT (B.ds f i) z = _ := DFunLike.congr_fun h₁ (B.T z)
  have h₅ : B.ds (B.dT f) i z = _ := DFunLike.congr_fun h₂ (B.e i.succ z)
  have h₆ := congrArg (fderivWithin ℝ f (slab s) z) (B.bracket_frame hz i)
  rw [map_sub,map_add,map_smul,map_sum] at h₆
  simp only [map_smul,smul_eq_mul] at h₆
  rw [h₄,h₅]
  change (fderivWithin ℝ f (slab s) z (fderivWithin ℝ (B.e i.succ) (slab s) z (B.T z)) +
    fderivWithin ℝ (fderivWithin ℝ f (slab s)) (slab s) z (B.T z) (B.e i.succ z)) -
      (fderivWithin ℝ f (slab s) z (fderivWithin ℝ B.T (slab s) z (B.e i.succ z)) +
        fderivWithin ℝ (fderivWithin ℝ f (slab s)) (slab s) z (B.e i.succ z) (B.T z)) = _
  rw [h₃]
  refine Eq.trans ?_ h₆
  ring

theorem lapse_smooth : ContDiffOn ℝ ∞ B.n (slab s) := regular B.smooth_n

/-- The acceleration entries are the frame derivatives of the logarithm of the lapse. -/
theorem ds_lapse (hz : z ∈ slab s) (i : Fin 3) : B.ds B.n i z = B.n z * B.aa i z := by
  have hn := (B.n_pos hz).ne'
  have hf : ContDiffOn ℝ ∞ (fun y : ChartPoint => y.1) (slab s) := contDiffOn_fst
  have hD (y : ChartPoint) (hy : y ∈ slab s) :
      fderivWithin ℝ (fun y : ChartPoint => y.1) (slab s) y = .fst ℝ ℝ X :=
    (hasFDerivAt_fst.hasFDerivWithinAt).fderivWithin (B.unique y hy)
  have h₁ : EqOn (B.dT fun y => y.1) (fun y => (B.n y)⁻¹) (slab s) := fun y hy => by
    rw [dT,hD y hy]
    rfl
  have h₂ (j : Fin 3) : EqOn (B.ds (fun y => y.1) j) (fun _ => 0) (slab s) := fun y hy => by
    rw [ds,hD y hy]
    exact B.spatial_time hy j
  have h₃ := B.bracket hf hz i
  have h₄ : B.dT (B.ds (fun y => y.1) i) z = 0 := by
    have hc : fderivWithin ℝ (fun _ : ChartPoint => (0:ℝ)) (slab s) z = 0 := by simp
    rw [dT,fderivWithin_congr (h₂ i) (h₂ i hz),hc,zero_apply]
  have h₅ : B.ds (B.dT fun y => y.1) i z = -((B.n z ^ 2)⁻¹ * B.ds B.n i z) := by
    have hd := ((B.lapse_smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt)
    have hi := ((hasDerivAt_inv hn).comp_hasFDerivWithinAt z hd).fderivWithin (B.unique z hz)
    rw [ds,fderivWithin_congr h₁ (h₁ hz)]
    refine (DFunLike.congr_fun hi (B.e i.succ z)).trans ?_
    rw [smul_apply,smul_eq_mul,neg_mul]
    rfl
  have h₆ : ∑ j : Fin 3, B.CC i j z * B.ds (fun y => y.1) j z = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [h₂ j hz,mul_zero]
  rw [h₄,h₅,h₆,h₁ hz,add_zero,zero_sub,neg_neg] at h₃
  field_simp at h₃
  exact h₃

theorem log_lapse (hz : z ∈ slab s) (i : Fin 3) :
    B.ds (fun y => Real.log (B.n y)) i z = B.aa i z := by
  have hn := (B.n_pos hz).ne'
  have hd := ((B.lapse_smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  have h := (hd.log hn).fderivWithin (B.unique z hz)
  refine (DFunLike.congr_fun h (B.e i.succ z)).trans ?_
  change (B.n z)⁻¹ * B.ds B.n i z = _
  rw [B.ds_lapse hz,inv_mul_cancel_left₀ hn]

/-- **Lemma** `st:fd109-1:lapse-commutator`, the frame derivatives of `Tn`. -/
theorem lapse_mixed (hz : z ∈ slab s) (i : Fin 3) : B.ds (B.dT B.n) i z =
    B.n z * (B.dT (B.aa i) z - ∑ j : Fin 3, B.CC i j z * B.aa j z) := by
  have h₁ := B.bracket B.lapse_smooth hz i
  have he : EqOn (B.ds B.n i) (fun y => B.n y * B.aa i y) (slab s) := fun _ hy => B.ds_lapse hy i
  have h₂ : B.dT (B.ds B.n i) z = B.n z * B.dT (B.aa i) z + B.aa i z * B.dT B.n z := by
    have hn := ((B.lapse_smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt)
    have ha := (((B.aa_smooth i).differentiableOn (by simp) z hz).hasFDerivWithinAt)
    rw [dT,fderivWithin_congr he (he hz)]
    exact DFunLike.congr_fun ((hn.mul ha).fderivWithin (B.unique z hz)) (B.T z)
  have h₃ : ∑ j : Fin 3, B.CC i j z * B.ds B.n j z =
      B.n z * ∑ j : Fin 3, B.CC i j z * B.aa j z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [B.ds_lapse hz]
    ring
  rw [h₂,h₃] at h₁
  linarith only [h₁]

/-- **Lemma** `st:fd109-1:lapse-commutator`, the leaf Hessian of `Tn`. -/
theorem lapse_mixed_hessian {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) (l i : Fin 3) :
    DivCurl.tensorBlock (B.leafFrame (z := (t,x)) ⟨ht,mem_univ _⟩)
      (Tensor.hessian Initial.basis (B.leaf_riemannian ht).toSmoothMetric
        (fun y => B.dT B.n (t,y)) x) l i =
      B.aa l (t,x) * B.ds (B.dT B.n) i (t,x) -
        ∑ j : Fin 3, B.A l.succ (t,x) j.succ i.succ * B.ds (B.dT B.n) j (t,x) +
          B.n (t,x) * (B.ds (B.dT (B.aa i)) l (t,x) -
            ∑ j : Fin 3, B.ds (B.CC i j) l (t,x) * B.aa j (t,x) -
              ∑ j : Fin 3, B.CC i j (t,x) * B.ds (B.aa j) l (t,x)) := by
  let z : ChartPoint := (t,x)
  have hz : z ∈ slab s := ⟨ht,mem_univ _⟩
  rw [B.hessian_entries (B.dT_smooth B.lapse_smooth) ht x l i]
  have he : EqOn (B.ds (B.dT B.n) i)
      (fun y => B.n y * (B.dT (B.aa i) y - ∑ j : Fin 3, B.CC i j y * B.aa j y)) (slab s) :=
    fun _ hy => B.lapse_mixed hy i
  have dd {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) :=
    (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hs : HasFDerivWithinAt (fun y => ∑ j : Fin 3, B.CC i j y * B.aa j y)
      (∑ j : Fin 3, (B.CC i j z • fderivWithin ℝ (B.aa j) (slab s) z +
        B.aa j z • fderivWithin ℝ (B.CC i j) (slab s) z)) (slab s) z :=
    .fun_sum fun j _ => (dd (B.CC_smooth i j)).mul (dd (B.aa_smooth j))
  have h₁ := ((dd B.lapse_smooth).mul ((dd (B.dT_smooth (B.aa_smooth i))).sub hs)).fderivWithin
    (B.unique z hz)
  have h₂ : B.ds (B.ds (B.dT B.n) i) l z =
      B.n z * (B.ds (B.dT (B.aa i)) l z - ∑ j : Fin 3, (B.CC i j z * B.ds (B.aa j) l z +
        B.aa j z * B.ds (B.CC i j) l z)) +
      (B.dT (B.aa i) z - ∑ j : Fin 3, B.CC i j z * B.aa j z) * B.ds B.n l z := by
    rw [ds,fderivWithin_congr he (he hz)]
    refine (DFunLike.congr_fun h₁ (B.e l.succ z)).trans ?_
    simp only [add_apply,smul_apply,sub_apply,sum_apply,smul_eq_mul]
    rfl
  change B.ds (B.ds (B.dT B.n) i) l z - _ = _
  rw [h₂,B.ds_lapse hz,Finset.sum_add_distrib]
  change _ = B.aa l z * B.ds (B.dT B.n) i z - _ + _
  rw [B.lapse_mixed hz i,Finset.sum_congr rfl fun j _ => mul_comm (B.aa j z) (B.ds (B.CC i j) l z)]
  ring

end Curvature.Optical.Lapse.Data
