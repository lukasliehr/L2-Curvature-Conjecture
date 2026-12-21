import Curvature.Parabolic.Continuation.Weighted

/-!
# A common open neighbourhood of strict slope and speed bounds

For Lemma 53.31, weighted decay of the three first derivatives
makes both inequalities strict off a single disk for the entire
extension. Inside this disk use the tube lemma on the compact set
of parameters, the terminal slice and the disk.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity.Parameters
open Parabolic
open Parabolic.Graph (Plane)
open Parabolic.Continuation
open Curvature.Parabolic.Pointwise (Point strip core)
open Sobolev (axis)

abbrev Site := Point Plane

def part (D : Set Site) (r : Site → ℝ) (v x : Site) := fderivWithin ℝ r D x v

def gradient (D : Set Site) (r : Site → ℝ) (x : Site) : Plane :=
  WithLp.toLp 2 fun i : Fin 2 => part D r (0,0,axis i) x

def good (D : Set Site) (r : Site → ℝ) (x : Site) :=
  ‖gradient D r x‖ < ε₀ ∧ 0 < 1 + part D r (0,1,0) x

variable {b : ℝ} {U K : Set Plane} {r : Site → ℝ}
    (h : Weighted.Incoming (-2) b 1 U r)
local notation "D" => strip (-2) b U
include h

theorem part_smooth (v : Site) : ContDiffOn ℝ ∞ (part D r v) D :=
  (h.smooth.fderivWithin (Decay.unique h.lt h.open_set)
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem open_good : IsOpen (core (-2) b U ∩ {x | good D r x}) := by
  let V := core (-2) b U
  have ho : IsOpen V := h.open_set.prod (isOpen_Ioo.prod isOpen_univ)
  have hc : V ⊆ D := fun _ hz => ⟨hz.1,Ioo_subset_Icc_self hz.2.1,hz.2.2⟩
  have hg : ContDiffOn ℝ ∞ (gradient D r) D :=
    (contDiffOn_piLp 2).mpr fun i => part_smooth h (0,0,axis i)
  have ht := ((part_smooth h (0,1,0)).continuousOn.const_add 1).mono hc
  have hl := (hg.continuousOn.norm.mono hc).isOpen_inter_preimage ho
    (isOpen_Iio (a := ε₀))
  have hr := ht.isOpen_inter_preimage ho (isOpen_Ioi (a := (0:ℝ)))
  convert! hl.inter hr using 1
  ext x
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,
    fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem part_small (hk : IsCompact K) (hK : K ⊆ U) (v : Site) {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, ∀ x ∈ strip (-2) b K, R < ‖x.2.2‖ → ‖part D r v x‖ < c := by
  obtain ⟨C,_,hb⟩ := (h.jets 1 (fun _ => v)).1 K hk hK 1 zero_le_one
  refine ⟨C/c,fun x hx hy => ?_⟩
  have he := hb x hx
  have hm : x ∈ D := ⟨hK hx.1,hx.2⟩
  rw [Decay.jet,iteratedFDerivWithin_one_apply (Decay.unique h.lt h.open_set x hm),
    Weight.power,Real.rpow_one] at he
  apply lt_of_mul_lt_mul_left _ (Weight.pos x.2.2).le
  exact he.trans_lt ((div_lt_iff₀ hc).mp (hy.trans_le (Weight.norm_le _)))

theorem outer (hk : IsCompact K) (hK : K ⊆ U) :
    ∃ R : ℝ, ∀ x ∈ strip (-2) b K, R < ‖x.2.2‖ → good D r x := by
  obtain ⟨R,hR⟩ := part_small h hk hK (0,1,0) one_pos
  obtain ⟨A,hA⟩ := part_small h hk hK (0,0,axis 0) (half_pos ε₀_pos)
  obtain ⟨B,hB⟩ := part_small h hk hK (0,0,axis 1) (half_pos ε₀_pos)
  refine ⟨max R (max A B),fun x hx hy => ?_⟩
  obtain ⟨hr,ha⟩ := max_lt_iff.mp hy
  obtain ⟨ha,hb⟩ := max_lt_iff.mp ha
  have hv := hR _ hx hr
  rw [Real.norm_eq_abs] at hv
  refine ⟨?_,by linarith [(abs_lt.mp hv).1]⟩
  apply (sq_lt_sq₀ (norm_nonneg _) ε₀_pos.le).mp
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  change ‖part D r (0,0,axis 0) x‖^2 + ‖part D r (0,0,axis 1) x‖^2 < _
  nlinarith only [pow_lt_pow_left₀ (hA _ hx ha) (norm_nonneg _) (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ (hB _ hx hb) (norm_nonneg _) (by decide : 2 ≠ 0),sq_nonneg ε₀]

theorem gaps (hb : 2 < b) (hk : IsCompact K) (hK : K ⊆ U)
    (hg : ∀ l ∈ U, ∀ y, good D r (l,2,y)) :
    ∃ V : Set Plane, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∃ B, 2 < B ∧ B < b ∧ ∀ l ∈ V, ∀ s ∈ Icc 2 B, ∀ y, good D r (l,s,y) := by
  obtain ⟨d,hd,hL⟩ := hk.exists_cthickening_subset_open h.open_set hK
  let L := cthickening d K
  have hl : IsCompact L := hk.cthickening
  obtain ⟨R,hR⟩ := outer h hl hL
  let A := closedBall (0 : Plane) R
  let F (z : ℝ × Plane × Plane) : Site := (z.2.1,z.1,z.2.2)
  have ho := (open_good h).preimage (show Continuous F by unfold F; fun_prop)
  have hs : ({2} : Set ℝ) ×ˢ L ×ˢ A ⊆ F ⁻¹' (core (-2) b U ∩ {x | good D r x}) := by
    rintro ⟨t,l,y⟩ ⟨ht,hl,_⟩
    change t = 2 at ht
    subst t
    exact ⟨⟨hL hl,⟨by norm_num,hb⟩,mem_univ _⟩,hg _ (hL hl) y⟩
  obtain ⟨T,Z,hT,_,ht,hz,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (hl.prod (isCompact_closedBall _ _)) ho hs
  obtain ⟨δ,hδ,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hT.mem_nhds (ht (mem_singleton _)))
  obtain ⟨B,hB,hb'⟩ := exists_between (lt_min hb (lt_add_of_pos_right _ hδ))
  have hV : thickening d K ⊆ L := thickening_subset_cthickening ..
  refine ⟨thickening d K,isOpen_thickening,self_subset_thickening hd _,hV.trans hL,
    B,hB,hb'.trans_le (min_le_left ..),?_⟩
  intro l hl s hs y
  have hlt : s < b := hs.2.trans_lt (hb'.trans_le (min_le_left ..))
  by_cases hy : y ∈ A
  · have ht' : s ∈ T := by
      apply hi
      rw [mem_closedBall,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2,hb'.trans_le (min_le_right b (2+δ))]
    exact (hsub (show (s,l,y) ∈ T ×ˢ Z from ⟨ht',hz ⟨hV hl,hy⟩⟩)).2
  exact hR _ ⟨hV hl,⟨by linarith [hs.1],hlt.le⟩,mem_univ _⟩
    (lt_of_not_ge fun he => hy (mem_closedBall_zero_iff.mpr he))

end Curvature.Initial.Continuity.Parameters
