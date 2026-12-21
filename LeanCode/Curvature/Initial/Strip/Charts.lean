import Curvature.Initial.Strip.Charts.Vertical

/-!
# The inverse in a smooth moving chart

Parts 1 and 3 of `st:PI-regx:forced-strip:theorem`. The chosen
maximal graphs supply the common physical inverse in any horizontal
basis. The local extensions near the end leaves agree on full open
neighbourhoods with this inverse on the continued family.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.Strip.Charts
open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ)
open Continuity (times)
open Continuity.Parameters (Family Bounds)
open GraphExtension (plus Phi_at)
open Sobolev (axis)

structure Joint (F : Family) : Prop where
  graph : ∀ l (hl : l ∈ F.Λ), ∀ w : Label, (F.u l hl).solution.f w = w.1 + F.value (l,w)
  smooth : ContDiffOn ℝ ∞ F.value (Pointwise.strip (-2) 2 F.Λ)
  smooth_height : ContDiffOn ℝ ∞ (fun w : Pointwise.Point Plane => height F w.1 w.2)
    (Pointwise.strip (-2) 2 F.Λ)
  weighted : Bounds F.Λ 2 F.value
  extensions : ∀ K : Set Plane, IsCompact K → K ⊆ F.Λ → F.Extension K
  terminal : ∀ l ∈ F.Λ, ∀ v, ∃ W : Set (Pointwise.Point Plane),
    IsOpen W ∧ (l,2,v) ∈ W ∧ ContDiffOn ℝ ∞ F.value W
  actual : ∀ l (hl : l ∈ F.Λ), height F l = (F.u l hl).solution.f
  physical_eq : ∀ p : Site, ∀ hl : p.2 ∈ F.Λ, inverse F p =
    physical (F.Q p.2) (F.S p.2) (F.u p.2 hl).solution.f p.1
  open_strict : IsOpen (strict F)
  smooth_inverse : ContDiffOn ℝ ∞ (inverse F) (strict F)
  local_inverse : ∀ p ∈ closed F, ∃ W : Set Site,
    IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ (inverse F) W
  root : ∀ p ∈ closed F, inverse F p ∈ times 2 ∧
    Φ (height F p.2) (inverse F p,y F p) = coordinates F p
  reciprocal : ∀ p (hp : p ∈ closed F), fderiv ℝ (inverse F) p (direction F p) =
    ((F.u p.2 hp.1).solution.dt (inverse F p,y F p))⁻¹
  positive : ∀ p ∈ closed F, 0 < fderiv ℝ (inverse F) p (direction F p)

theorem joint (F : Family) : Joint F := by
  obtain ⟨hs,hb,he,_⟩ := F.regularity
  refine ⟨fun _ hl w => congrFun (height_eq F hl).symm w,hs,contDiffOn_snd.fst.add hs,hb,he,?_,fun _ hl => height_eq F hl,
    ?_,open_strict F,joint_inverse F,fun _ hp => inverse_neighbourhood F hp,?_,
    fun _ hp => reciprocal F hp,fun _ hp => positive F hp⟩
  · intro l hl v
    obtain ⟨V,d,ho,hV,_,hd,_,hc,_⟩ := he {l} isCompact_singleton (singleton_subset_iff.mpr hl)
    exact ⟨Pointwise.core (-2) (2+d) V,ho.prod (isOpen_Ioo.prod isOpen_univ),
      ⟨hV (mem_singleton _),⟨by norm_num,lt_add_of_pos_right _ hd⟩,trivial⟩,
      hc.mono fun _ hw => ⟨hw.1,Ioo_subset_Icc_self hw.2.1,hw.2.2⟩⟩
  · intro p hl
    rw [inverse,height_eq F hl]
    rfl
  · intro p hp
    obtain ⟨ht,hz⟩ := root_inverse F hp
    exact ⟨ht,(Phi_at ht.1 _).symm.trans (graph_of_root F hz)⟩

end Curvature.Initial.Strip.Charts
