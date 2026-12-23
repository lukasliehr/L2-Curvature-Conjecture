import Curvature.Measure.ProductDivergence

/-!
# Smooth orthonormal frames up to the faces of a domain

For `st:fd109-1:cutoff-flux` and `st:fd109-1:cylinder-energy`. Along a smooth orthonormal frame
of a positive metric the connection coefficients are skew, and their antisymmetric part gives
the commutator of two frame derivatives. The divergence of a combination of the frame follows.
All derivatives are taken within the domain, so the formulas hold at its faces.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open Chart (Form Lin)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth orthonormal frame of a positive metric on a domain with faces. -/
structure FaceFrame (h : E → Form E) (D : Set E) (e : Fin 3 → E → E) : Prop where
  unique : UniqueDiffOn ℝ D
  dense : D ⊆ closure (interior D)
  metric : Chart.IsPositiveOn h D
  smooth : ∀ i, ContDiffOn ℝ ∞ (e i) D
  ortho : ∀ z ∈ D, ∀ i j, h z (e i z) (e j z) = if i = j then 1 else 0
  dim : finrank ℝ E = 3

section Definitions

variable (h : E → Form E) (D : Set E) (e : Fin 3 → E → E)

/-- The frame derivative within the domain. -/
def along (f : E → ℝ) (i : Fin 3) (z : E) : ℝ := fderivWithin ℝ f D z (e i z)

/-- The connection coefficient `h(∇_{e_i} e_j, e_l)`. -/
def conn (i l j : Fin 3) (z : E) : ℝ := h z (Chart.covWithin h D (e j) z (e i z)) (e l z)

end Definitions

namespace FaceFrame

variable {h : E → Form E} {D : Set E} {e : Fin 3 → E → E} (F : FaceFrame h D e) {z : E}

section Metric

include F

theorem symm (hz : z ∈ D) (v w : E) : h z v w = h z w v := F.metric.symm z hz v w

theorem ext (hz : z ∈ D) {v w : E} (H : ∀ u, h z v u = h z w u) : v = w := by
  by_contra hn
  have hp := F.metric.positive z hz (v-w) (sub_ne_zero.mpr hn)
  rw [map_sub (h z) v w,sub_apply,H,sub_self] at hp
  exact hp.false

theorem diff (hz : z ∈ D) : DifferentiableWithinAt ℝ h D z :=
  (F.metric.smooth z hz).differentiableWithinAt (by simp)

theorem frame_diff (i : Fin 3) (hz : z ∈ D) : DifferentiableWithinAt ℝ (e i) D z :=
  (F.smooth i z hz).differentiableWithinAt (by simp)

/-- The derivative of a scalar entry of the metric along constant vectors. -/
theorem entry_deriv (hz : z ∈ D) (u v w : E) :
    fderivWithin ℝ (fun y => h y v w) D z u = fderivWithin ℝ h D z u v w := by
  have hd := (((F.diff hz).hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const v z D)).clm_apply
    (hasFDerivWithinAt_const w z D)).fderivWithin (F.unique z hz)
  rw [hd]
  simp

theorem deriv_symm (hz : z ∈ D) (u v w : E) :
    fderivWithin ℝ h D z u v w = fderivWithin ℝ h D z u w v := by
  rw [← F.entry_deriv hz,← F.entry_deriv hz]
  exact DFunLike.congr_fun (fderivWithin_congr (fun y hy => F.symm hy v w) (F.symm hz v w)) u

variable [FiniteDimensional ℝ E]

theorem invertible (hz : z ∈ D) : (h z).IsInvertible :=
  Form.invertible_of_injective fun _ _ H => F.ext hz fun u => DFunLike.congr_fun H u

theorem lower (hz : z ∈ D) (u v w : E) : 2 * h z (Chart.connectionWithin h D z u v) w =
    fderivWithin ℝ h D z u v w + fderivWithin ℝ h D z v u w - fderivWithin ℝ h D z w u v := by
  have H : h z (Chart.connectionWithin h D z u v) = Chart.koszul (fderivWithin ℝ h D z) u v :=
    (F.invertible hz).self_apply_inverse _
  rw [H,Chart.koszul_apply]
  ring

theorem connection_symm (hz : z ∈ D) (u v : E) :
    Chart.connectionWithin h D z u v = Chart.connectionWithin h D z v u := by
  refine F.ext hz fun w => ?_
  have h₁ := F.lower hz u v w
  have h₂ := F.lower hz v u w
  rw [F.deriv_symm hz w v u] at h₂
  linarith only [h₁,h₂]

theorem compatible (hz : z ∈ D) (u v w : E) : fderivWithin ℝ h D z u v w =
    h z (Chart.connectionWithin h D z u v) w + h z v (Chart.connectionWithin h D z u w) := by
  have h₁ := F.lower hz u v w
  have h₂ := F.lower hz u w v
  rw [F.symm hz _ v,F.deriv_symm hz u w v,F.deriv_symm hz v u w,F.deriv_symm hz w u v] at h₂
  rw [F.deriv_symm hz v u w,F.deriv_symm hz w u v] at h₁
  linarith only [h₁,h₂]

/-- The metric product rule for vector fields. -/
theorem pairing (hz : z ∈ D) {Y Z : E → E} (hY : DifferentiableWithinAt ℝ Y D z)
    (hZ : DifferentiableWithinAt ℝ Z D z) (u : E) :
    fderivWithin ℝ (fun y => h y (Y y) (Z y)) D z u =
      h z (Chart.covWithin h D Y z u) (Z z) + h z (Y z) (Chart.covWithin h D Z z u) := by
  have hd := (((F.diff hz).hasFDerivWithinAt.clm_apply hY.hasFDerivWithinAt).clm_apply
    hZ.hasFDerivWithinAt).fderivWithin (F.unique z hz)
  refine (DFunLike.congr_fun hd u).trans ?_
  change h z (Y z) (fderivWithin ℝ Z D z u) +
    (h z (fderivWithin ℝ Y D z u) + fderivWithin ℝ h D z u (Y z)) (Z z) = _
  rw [Chart.covWithin_apply,Chart.covWithin_apply,add_apply,F.compatible hz,map_add,map_add,
    add_apply]
  ring

end Metric

section Frame

include F

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The frame as a basis at a point. -/
theorem exists_basis (hz : z ∈ D) : ∃ b : Basis (Fin 3) ℝ E, ∀ i, b i = e i z := by
  have hi : LinearIndependent ℝ fun i => e i z := Fintype.linearIndependent_iff.mpr fun t ht i => by
    have H := congrArg (h z (e i z)) ht
    simpa only [map_sum,map_smul,F.ortho z hz,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq,map_zero] using H
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hi (by rw [F.dim,Fintype.card_fin]),fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi _) i⟩

omit [FiniteDimensional ℝ E] in
/-- Vectors are the combinations of the frame with their pairings. -/
theorem expand (hz : z ∈ D) (v : E) : v = ∑ l, h z v (e l z) • e l z := by
  obtain ⟨b,hb⟩ := F.exists_basis hz
  have hr (l) : b.repr v l = h z v (e l z) := by
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul,sum_apply,smul_apply,hb,F.ortho z hz,smul_eq_mul,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  conv_lhs => rw [← b.sum_repr v]
  exact Finset.sum_congr rfl fun l _ => by rw [hr,hb]

theorem conn_skew (hz : z ∈ D) (i l j : Fin 3) : conn h D e i l j z = -conn h D e i j l z := by
  have H := F.pairing hz (F.frame_diff j hz) (F.frame_diff l hz) (e i z)
  have hc : fderivWithin ℝ (fun y => h y (e j y) (e l y)) D z = 0 := by
    rw [fderivWithin_congr (fun y hy => F.ortho y hy j l) (F.ortho z hz j l)]
    exact fderivWithin_const_apply _
  rw [hc,zero_apply,F.symm hz (e j z)] at H
  change 0 = conn h D e i l j z + conn h D e i j l z at H
  linarith only [H]

/-- The bracket of two frame fields. -/
theorem bracket (hz : z ∈ D) (i j : Fin 3) :
    fderivWithin ℝ (e j) D z (e i z) - fderivWithin ℝ (e i) D z (e j z) =
      ∑ l, (conn h D e i l j z - conn h D e j l i z) • e l z := by
  have H : fderivWithin ℝ (e j) D z (e i z) - fderivWithin ℝ (e i) D z (e j z) =
      Chart.covWithin h D (e j) z (e i z) - Chart.covWithin h D (e i) z (e j z) := by
    rw [Chart.covWithin_apply,Chart.covWithin_apply,F.connection_symm hz (e i z) (e j z)]
    abel
  rw [H]
  refine (F.expand hz _).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_sub,sub_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem along_smooth {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f D) (i : Fin 3) :
    ContDiffOn ℝ ∞ (along D e f i) D :=
  (hf.fderivWithin F.unique (by simp)).clm_apply (F.smooth i)

/-- The commutator of two frame derivatives. -/
theorem commute {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f D) (hz : z ∈ D) (i j : Fin 3) :
    along D e (along D e f j) i z - along D e (along D e f i) j z =
      ∑ l, (conn h D e i l j z - conn h D e j l i z) * along D e f l z := by
  have hd := (((hf.fderivWithin F.unique (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).differentiableOn
    (by simp)) z hz).hasFDerivWithinAt
  have H (i j : Fin 3) : along D e (along D e f j) i z =
      fderivWithin ℝ f D z (fderivWithin ℝ (e j) D z (e i z)) +
        fderivWithin ℝ (fderivWithin ℝ f D) D z (e i z) (e j z) :=
    DFunLike.congr_fun ((hd.clm_apply (F.frame_diff j hz).hasFDerivWithinAt).fderivWithin
      (F.unique z hz)) (e i z)
  have hs : fderivWithin ℝ (fderivWithin ℝ f D) D z (e i z) (e j z) =
      fderivWithin ℝ (fderivWithin ℝ f D) D z (e j z) (e i z) :=
    (hf z hz).isSymmSndFDerivWithinAt
      (by simpa using (WithTop.coe_le_coe.mpr le_top : ((2:ℕ∞) : WithTop ℕ∞) ≤ ∞)) F.unique
        (F.dense hz) hz _ _
  have hb := congrArg (fderivWithin ℝ f D z) (F.bracket hz i j)
  rw [map_sub,map_sum] at hb
  simp only [map_smul,smul_eq_mul] at hb
  rw [H,H,hs,add_sub_add_right_eq_sub,hb]
  rfl

/-- The divergence of a combination of the frame. -/
theorem divergence {c : Fin 3 → E → ℝ} (hc : ∀ i, DifferentiableWithinAt ℝ (c i) D z)
    (hz : z ∈ D) : Chart.divergenceWithin h D (fun y => ∑ i, c i y • e i y) z =
      ∑ m, (along D e (c m) m z + c m z * ∑ i, conn h D e i i m z) := by
  obtain ⟨b,hb⟩ := F.exists_basis hz
  have ho (i j) : h z (b i) (b j) = if i = j then 1 else 0 := by rw [hb,hb,F.ortho z hz]
  have hd (i : Fin 3) : HasFDerivWithinAt (fun y => c i y • e i y)
      (c i z • fderivWithin ℝ (e i) D z + (fderivWithin ℝ (c i) D z).smulRight (e i z)) D z :=
    (hc i).hasFDerivWithinAt.smul (F.frame_diff i hz).hasFDerivWithinAt
  have hs := (HasFDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) => hd i).fderivWithin
    (F.unique z hz)
  have hv (v : E) : Chart.covWithin h D (fun y => ∑ i, c i y • e i y) z v =
      ∑ i, (fderivWithin ℝ (c i) D z v • e i z + c i z • Chart.covWithin h D (e i) z v) := by
    rw [Chart.covWithin_apply,hs,sum_apply,map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Chart.covWithin_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,
      smul_add]
    abel
  rw [Chart.divergenceWithin_ortho ho]
  simp only [hb,hv,map_sum,map_add,map_smul,sum_apply,add_apply,smul_apply,smul_eq_mul,
    F.ortho z hz,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm

end Frame

end FaceFrame

end Curvature.Optical.FixedFace
