import Curvature.WaveAtlas.Forms.Setting

/-!
# Entry estimates for a wave slice

In `st:fd203-3:forms`, the Schur identity for the inverse metric
bounds each entry of the inverse spatial matrix by L + L³. This
is the bound needed for the rank-two tensor contraction.
-/

open Filter Module Set Matrix
open scoped ENNReal ContDiff Topology Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Forms
open Weighted (X)
open Sobolev (axis)
open Einstein (metric point spacePart spacetime spatial Sym Mat)
open Einstein.CanonicalData (sliceIn)


theorem of_jetNorm {L J : ℝ} {O : Set Einstein.X} {G : Einstein.X → Sym 4}
    (hL : 1 ≤ L) (hJ : 1 ≤ J) (ho : IsOpen O) (hg : ContDiffOn ℝ ∞ G O)
    (hv : MapsTo G O (Einstein.canonicalSet L))
    (hd : ∀ z ∈ O, Einstein.jetNorm (Einstein.jet G z) ≤ J) : Setting L J O G := by
  refine ⟨hL,hJ,ho,hg,hv,fun z hz i j k => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (Einstein.jetEntries (Einstein.jet G z)) (i,j,k)).trans (hd z hz)

theorem of_operator {L J : ℝ} {O : Set Einstein.X} {G : Einstein.X → Sym 4}
    (hL : 1 ≤ L) (hJ : 1 ≤ J) (ho : IsOpen O) (hg : ContDiffOn ℝ ∞ G O)
    (hv : MapsTo G O (Einstein.canonicalSet L))
    (hd : ∀ z ∈ O, ‖fderiv ℝ G z‖ ≤ J) : Setting L J O G := by
  refine ⟨hL,hJ,ho,hg,hv,fun z hz i j k => (Einstein.matrix_entry_le _ j k).trans ?_⟩
  exact ((fderiv ℝ G z).le_opNorm (axis i)).trans (by simpa using hd z hz)

namespace Setting
variable {L J : ℝ} {O : Set Einstein.X} {G : Einstein.X → Sym 4}
    (P : Setting L J O G) {z : Einstein.X}
include P

theorem inverse_entry (hz : z ∈ O) (i j : Fin 4) : |(G z).val⁻¹ i j| ≤ L :=
  (Einstein.matrix_entry_le _ i j).trans (P.values hz).2.2.1

theorem lapse_bounds (hz : z ∈ O) :
    L⁻¹ ≤ Einstein.NormalFlow.lapse G z ∧ Einstein.NormalFlow.lapse G z ≤ L := by
  have hn := P.negative hz
  have hu := P.inverse_entry hz 0 0
  rw [abs_of_neg hn] at hu
  have hl : L⁻¹ ≤ -((G z).val⁻¹ 0 0) := le_neg.mpr (P.values hz).2.2.2.1
  have hh := Real.sqrt_pos.mpr (neg_pos.mpr hn)
  have he : √(-((G z).val⁻¹ 0 0)) ≤ L :=
    Real.sqrt_le_iff.mpr ⟨P.positive.le,hu.trans (by nlinarith [P.bound])⟩
  have hi := inv_pos.mpr P.positive
  refine ⟨(inv_le_inv₀ P.positive hh).mpr he,(inv_le_comm₀ hh P.positive).mpr ?_⟩
  apply le_of_sq_le_sq _ hh.le
  rw [Real.sq_sqrt (neg_pos.mpr hn).le,sq]
  exact (mul_le_of_le_one_left hi.le (inv_le_one_of_one_le₀ P.bound)).trans hl

theorem inverse_spatial (hz : z ∈ O) :
    (spatial (G z).val)⁻¹ = Einstein.schur (G z).val⁻¹ := by
  have hu := P.admissible hz
  have hs := (Einstein.schur_positive hu.2.1 hu.2.2).isUnit
  rw [Einstein.inverse_spatial_block (Einstein.symm _) hu.1 hu.2.1 hu.2.2,
    Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hs)]

theorem spatial_entry (hz : z ∈ O) (i j : Fin 3) : |(spatial (G z).val)⁻¹ i j| ≤ B L := by
  have hi := (inv_le_comm₀ (neg_pos.mpr (P.negative hz)) P.positive).mpr
    (le_neg.mpr (P.values hz).2.2.2.1)
  rw [P.inverse_spatial hz,Einstein.schur,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply]
  refine (abs_add_le _ _).trans (add_le_add (P.inverse_entry hz i.succ j.succ) ?_)
  rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr (neg_pos.mpr (P.negative hz)))]
  exact (mul_le_mul hi (mul_le_mul (P.inverse_entry hz 0 i.succ) (P.inverse_entry hz 0 j.succ)
    (abs_nonneg _) P.positive.le) (by positivity) P.positive.le).trans_eq (by ring)

theorem christoffel_bound (hz : z ∈ O) (i j k : Fin 4) :
    |Einstein.christoffel (G z) (Einstein.jet G z) k i j| ≤ 6*L*J := by
  have he (r : Fin 4) : |RicciCoordinates.L (Einstein.jetArray (Einstein.jet G z)) i j r| ≤ 3*J := by
    unfold RicciCoordinates.L Einstein.jetArray
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (P.derivative z hz i j r) (P.derivative z hz j i r)))
      (P.derivative z hz r i j)).trans_eq ?_)
    ring
  rw [Einstein.christoffel,RicciCoordinates.G,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    show |(G z).val⁻¹ k r * RicciCoordinates.L (Einstein.jetArray (Einstein.jet G z)) i j r| ≤
      L * (3*J) by
        rw [abs_mul]
        exact mul_le_mul (P.inverse_entry hz k r) (he r) (abs_nonneg _) P.positive.le)
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hs)
    (by norm_num : (0:ℝ) ≤ 1 / 2)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem k_entry (hz : z ∈ O) (i j : Fin 3) :
    |k G z (axis i) (axis j)| ≤ K₀ L J := by
  rw [P.k_eq hz,Einstein.CanonicalData.sliceIn_axis,Einstein.CanonicalData.sliceIn_axis,
    ← Einstein.christoffel_eq P.isOpen P.smooth P.regular hz,abs_mul,abs_neg,
    abs_of_pos (P.lapse_pos hz)]
  exact (mul_le_mul (P.lapse_bounds hz).2 (P.christoffel_bound hz _ _ _)
    (abs_nonneg _) P.positive.le).trans_eq (by unfold K₀; ring)

end Setting
end Curvature.WaveAtlas.Forms
