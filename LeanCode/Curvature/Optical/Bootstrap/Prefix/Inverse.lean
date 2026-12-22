import Curvature.Optical.Bootstrap.Prefix.Transport

/-!
# Smooth local inversion of the straightening

The domain of a spatial chart consists of the level and the two free
labels, while the target is Cartesian three-space. Use the augmented
inverse on these two models. Its first coordinate is time, so on the
given slab the local inverse agrees with the global fixed-time inverse.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Branch

open Sharp (X)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open ClosedData (mem)

variable {K₀ s : ℝ} {σ : Sign} {w₀ : Sphere} (B : Branch K₀ s σ w₀)

local notation "S" => 𝓘(ℝ,Space)
local notation "U" => ClosedData.cylinder 0 s Labels
local notation "W" => ClosedData.cylinder 0 s X

theorem inverse_local {q : ℝ × Labels} (hq : q ∈ U) :
    ∃ (V : Set Event) (Y : Event → Labels), IsOpen V ∧ (q.1,B.x q) ∈ V ∧
      ContDiffOn ℝ ∞ Y V ∧ ∀ z ∈ U, (z.1,B.x z) ∈ V → Y (z.1,B.x z) = z.2 := by
  obtain ⟨O,F,ho,hm,hf,he⟩ := (B.smooth q hq).open_extension
  let G (p : ℝ × Labels) := (p.1,F p)
  have hg : ContDiffOn ℝ ∞ G O := contDiffOn_fst.prodMk hf
  have hd := (hf.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have hg' := (hasFDerivAt_fst (p := q)).prodMk hd.hasFDerivAt
  have hw : (fun y => F (q.1,y)) =ᶠ[𝓝 q.2] fun y => B.x (q.1,y) := by
    have hc : ContinuousAt (fun y => (q.1,y)) q.2 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds hm)] with y hy using he ⟨mem hq.1,hy⟩
  have hi : Function.Injective (fderiv ℝ G q) := by
    intro x y hxy
    have H : fderiv ℝ G q (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    unfold G at H
    rw [hg'.fderiv] at H
    have h₀ : (x-y).1 = 0 := congrArg Prod.fst H
    have h₁ : fderiv ℝ F q (x-y) = 0 := congrArg Prod.snd H
    have h₂ : (x-y).2 = 0 := by
      apply B.slice_injective hq.1 q.2
      have hf' := hd.hasFDerivAt.comp q.2 (f := fun z : Labels => (q.1,z))
        (hasFDerivAt_prodMk_right q.1 q.2)
      rw [map_zero,← hw.fderiv_eq (𝕜 := ℝ)]
      change fderiv ℝ (F ∘ fun z => (q.1,z)) q.2 (x-y).2 = 0
      rw [hf'.fderiv]
      change fderiv ℝ F q (0,(x-y).2) = 0
      rw [← show x-y = ((0:ℝ),(x-y).2) from Prod.ext h₀ rfl]
      exact h₁
    exact sub_eq_zero.mp (Prod.ext h₀ h₂)
  have hr : finrank ℝ (ℝ × Labels) = finrank ℝ Event := by
    simp [Event,Labels,Sharp.X,Angular.Space,Sobolev.Domain,finrank_prod,finrank_self]
  let L := LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ G q).toLinearMap hi hr
  obtain ⟨e,ee,ha,hsub,_,hi'⟩ := smoothLocalInverse_of_linearEquiv ho hm hg (by simp)
    (L := L) rfl
  have hs : (q.1,B.x q) ∈ e.target := by
    rw [← he ⟨hq,hm⟩,show (q.1,F q) = e q from (congrFun ee q).symm]
    exact e.map_source ha
  refine ⟨e.target,fun w => (e.symm w).2,e.open_target,hs,hi'.snd,?_⟩
  intro z hz hv
  let w := e.symm (z.1,B.x z)
  have hp : G w = (z.1,B.x z) := (congrFun ee w).symm.trans (e.right_inv hv)
  have ht := congrArg Prod.fst hp
  change w.1 = z.1 at ht
  have hw' : w ∈ U := mem (ht.symm ▸ hz.1)
  have he' : B.x w = B.x z := (he ⟨hw',hsub (e.map_target hv)⟩).symm.trans (congrArg Prod.snd hp)
  apply (B.slice_bijective hz.1).1
  change B.x (z.1,w.2) = B.x (z.1,z.2)
  exact (congrArg B.x (Prod.ext ht.symm rfl : (z.1,w.2) = w)).trans he'

theorem inverse (z : ℝ) (ρ : OpenPartialHomeomorph Space Space) (hρ : ρ ∈ maximalAtlas S ∞ Space)
    (q : PlaneEvent) (hq : q ∈ W) (hx : B.face z q ∈ ρ.source) :
    ∃ (Y : Event → X) (V : Set Event), IsOpen V ∧ (B.transport z).ΦIn ρ q ∈ V ∧
      ContDiffOn ℝ ∞ Y V ∧ ∀ y ∈ W, B.face z y ∈ ρ.source →
        (B.transport z).ΦIn ρ y ∈ V → Y ((B.transport z).ΦIn ρ y) = y.2 := by
  obtain ⟨V,Y,ho,hm,hy,he⟩ := B.inverse_local (q := (q.1,z,q.2)) (mem hq.1)
  let χ := (OpenPartialHomeomorph.refl ℝ).prod ρ
  have hχ : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contDiffOn_fst.prodMk ((contMDiffOn_iff_contDiffOn.mp
      (contMDiffOn_symm_of_mem_maximalAtlas hρ)).comp contDiffOn_snd (fun _ hz => hz.2))
  have hs : (q.1,B.face z q) ∈ χ.source := ⟨mem_univ _,hx⟩
  have ht : (B.transport z).ΦIn ρ q ∈ χ.target ∩ χ.symm ⁻¹' V :=
    ⟨χ.map_source hs,show χ.symm (χ (q.1,B.face z q)) ∈ V by rw [χ.left_inv hs]; exact hm⟩
  refine ⟨fun y => (Y (χ.symm y)).2,_,χ.isOpen_inter_preimage_symm ho,ht,
    (hy.comp (hχ.mono inter_subset_left) inter_subset_right).snd,?_⟩
  intro y h hy' hV
  have hs' : (y.1,B.face z y) ∈ χ.source := ⟨mem_univ _,hy'⟩
  have hv : χ.symm (χ (y.1,B.face z y)) ∈ V := hV.2
  rw [χ.left_inv hs'] at hv
  change (Y (χ.symm (χ (y.1,B.face z y)))).2 = y.2
  rw [χ.left_inv hs']
  have hr := congrArg Prod.snd (he (y.1,z,y.2) (mem h.1) hv)
  exact hr

def chart (z : ℝ) : BroadFace.Chart s (ratio K₀) Space Space where
  time := B.time
  one_le := one_le_ratio K₀
  d := B.d
  full := B.full
  o := B.o
  u := z
  x := B.face z
  transport := B.transport z
  whole := B.whole z
  inverse := B.inverse z
  comparison q hq v := by
    have h := B.comparison z q hq v
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le B.one)
      (le_ratio K₀)) (sq_nonneg _)).trans h.1,h.2.trans
        (mul_le_mul_of_nonneg_right (le_ratio K₀) (sq_nonneg _))⟩
  lapse q hq := by
    have h := B.lapse (q.1,B.face z q) (mem hq.1)
    have h' := inv_anti₀ (by norm_num : (0:ℝ) < 2) (two_le_ratio K₀)
    rw [← one_div (2:ℝ)] at h'
    exact ⟨h'.trans h.1,h.2.trans (one_le_ratio K₀)⟩

end Curvature.Optical.Bootstrap.Branch
