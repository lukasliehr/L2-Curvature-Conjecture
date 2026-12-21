import Curvature.Initial.Strip.Charts.Family

/-!
# Joint implicit time on a common continuation

The unknown ranges over the affine extension and the actual maximal
graphs on a common open neighbourhood of a given parameter. Every
local root in this neighbourhood therefore gives the same inverse
time, including to either side of the original closed time interval.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.Strip.Charts
open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip vertical horizontal point)
open Continuity (Incoming region times)
open Continuity.Parameters (Family)
open GraphExtension (U plus Phi_at)
open Sobolev (axis)

variable (F : Family) {p : Site} {s : ℝ} {V : Set Plane} {B : ℝ}

def residual (q : Site × ℝ) :=
  extendedHeight F (q.1.2,q.2,y F q.1) - z F q.1

theorem smooth_residual (ho : IsOpen V) (hs : V ⊆ F.Λ)
    (hc : ContDiffOn ℝ ∞ F.value (Pointwise.strip (-2) B V)) :
    ContDiffOn ℝ ∞ (residual F) ((univ ×ˢ V) ×ˢ Iio B) := by
  have hm : MapsTo (Prod.fst : Site × ℝ → Site) ((univ ×ˢ V) ×ˢ Iio B) (univ ×ˢ F.Λ) :=
    fun _ h => ⟨trivial,hs h.1.2⟩
  exact ((extended_smooth F ho hs hc).comp
    (contDiffOn_fst.snd.prodMk (contDiffOn_snd.prodMk ((smooth_y F).comp contDiffOn_fst hm)))
    (fun _ h => ⟨h.1.2,h.2,trivial⟩)).sub ((smooth_z F).comp contDiffOn_fst hm)

theorem graph_of_root (hz : residual F (p,s) = 0) :
    Φ (plus (height F p.2)) (s,y F p) = coordinates F p := by
  change point (y F p) (extendedHeight F (p.2,s,y F p)) = _
  rw [show extendedHeight F (p.2,s,y F p) = z F p from sub_eq_zero.mp hz]
  exact Graph.point_split _

theorem phase_of_root (hl : p.2 ∈ F.Λ) (hs : (s:WithTop ℝ) < F.S p.2)
    (hz : residual F (p,s) = 0) : inverse F p = s := by
  rw [inverse,← graph_of_root F hz,height_eq F hl]
  exact identity (F.u _ hl) hs _

theorem root (hp : p ∈ closed F) :
    ∃ t ∈ times 2, residual F (p,t) = 0 := by
  have hl := hp.1
  have h := Continuity.incoming_prefix (F.u _ hl)
    (show (2:ℝ) ∈ times 2 from right_mem_Icc.mpr (by norm_num)) (F.last _ hl)
  have he : coordinates F p ∈ region 2 (height F p.2) := by
    have hh := hp.2
    unfold z top y at hh
    rw [height_eq F hl] at hh ⊢
    exact (h.mem_region _).mpr hh
  obtain ⟨⟨t,x⟩,ht,hx⟩ := he
  refine ⟨t,ht.1,?_⟩
  have ht' : -2 ≤ t := ht.1.1
  change plus (height F p.2) (t,horizontal (coordinates F p)) - vertical (coordinates F p) = 0
  rw [← hx,Graph.horizontal_Φ,Graph.vertical_Φ,GraphExtension.plus_at ht',sub_self]

theorem root_speed (hl : p.2 ∈ F.Λ) (hs : s ∈ times 2) :
    deriv (fun t => residual F (p,t)) s = (F.u _ hl).solution.dt (s,y F p) := by
  have ht := F.last p.2 hl
  have hd := F.prepared hl
  have h₀ : ((-1:ℝ):WithTop ℝ) < F.S p.2 :=
    (WithTop.coe_lt_coe.mpr (by norm_num : (-1:ℝ) < 2)).trans ht
  have hf := (Continuity.Flat.collar (F.u _ hl) hd h₀).height
  change deriv (fun t => plus (height F p.2) (t,y F p) - z F p) s = _
  rw [deriv_sub_const,height_eq F hl]
  exact GraphExtension.extended_speed _ hf hd ⟨hs.1,(WithTop.coe_le_coe.mpr hs.2).trans_lt ht⟩ _

set_option maxHeartbeats 450000 in
theorem local_inverse {V : Set Plane} (ho : IsOpen V) (hs : V ⊆ F.Λ)
    (hB : ∀ l ∈ V, (B:WithTop ℝ) < F.S l)
    (hc : ContDiffOn ℝ ∞ F.value (Pointwise.strip (-2) B V))
    {t : ℝ} (hm : (p,t) ∈ ((univ : Set Ambient) ×ˢ V) ×ˢ Iio B)
    (hz : residual F (p,t) = 0) (ha : deriv (fun s => residual F (p,s)) t ≠ 0) :
    ∃ W : Set Site, IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ (inverse F) W := by
  obtain ⟨W,J,φ,hw,hw',_,_,hsub,hφ,hc',_,he,_⟩ :=
    scalar_implicit (P := Site) (G := residual F) (p := p) (t₀ := t)
      (O := ((univ : Set Ambient) ×ˢ V) ×ˢ Iio B)
      (((isOpen_univ (X := Ambient)).prod ho).prod isOpen_Iio) (smooth_residual F ho hs hc) hm hz ha
  refine ⟨W,hw,hw',hc'.congr ?_⟩
  intro q hq
  have hh := hsub (show (q,φ q) ∈ W ×ˢ J from ⟨hq,hφ hq⟩)
  have hq' : q.2 ∈ V := hh.1.2
  exact phase_of_root F (hs hq') ((WithTop.coe_lt_coe.mpr
    (show φ q < B from hh.2)).trans (hB _ hq')) ((he q hq _ (hφ hq)).mpr rfl)

theorem speed_pos (hl : p.2 ∈ F.Λ) (hs : s ∈ times 2) :
    0 < (F.u _ hl).solution.dt (s,y F p) :=
  (F.u _ hl).speed _ ⟨hs.1,(WithTop.coe_le_coe.mpr hs.2).trans_lt (F.last _ hl)⟩ _

theorem inverse_neighbourhood (hp : p ∈ closed F) :
    ∃ W : Set Site, IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ (inverse F) W := by
  obtain ⟨V,d,ho,hV,hs,hd,hB,hc,_⟩ :=
    F.regularity.2.2.1 {p.2} isCompact_singleton (singleton_subset_iff.mpr hp.1)
  obtain ⟨t,ht,hz⟩ := root F hp
  have hm : (p,t) ∈ ((univ : Set Ambient) ×ˢ V) ×ˢ Iio (2+d) :=
    ⟨⟨trivial,hV (mem_singleton _)⟩,ht.2.trans_lt (lt_add_of_pos_right _ hd)⟩
  exact local_inverse F ho hs hB hc hm hz
    ((root_speed F hp.1 ht).trans_ne (speed_pos F hp.1 ht).ne')

theorem joint_inverse_at (hp : p ∈ closed F) :
    ContDiffAt ℝ ∞ (inverse F) p := by
  obtain ⟨_,ho,hm,hc⟩ := inverse_neighbourhood F hp
  exact hc.contDiffAt (ho.mem_nhds hm)

theorem strict_subset : strict F ⊆ closed F :=
  fun _ hp => ⟨hp.1,hp.2.1.le,hp.2.2.le⟩

theorem joint_inverse : ContDiffOn ℝ ∞ (inverse F) (strict F) :=
  fun _ hp => (joint_inverse_at F (strict_subset F hp)).contDiffWithinAt

end Curvature.Initial.Strip.Charts
