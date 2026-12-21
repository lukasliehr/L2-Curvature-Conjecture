import Curvature.Weighted.Elliptic.XGraph

/-!
# Real Euclidean graph classes in the mixed setting

The two Euclidean spaces of `st:weighted-elliptic-b:mixed-setting`.
Keep the actual ordered L⁴ Hessian and the weighted multi-index
class in the first graph. In the source graph the two entries
represent the weighted source and the source itself.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Weighted.Elliptic

namespace EuclideanClasses

abbrev Domain := Hs ℝ ℝ ⊤ 2 (-1/2)

def second (u : Domain) := hessian ⊤ (Hs.repr u)

theorem second_add (u v : Domain) : second (u+v) =ᵐ[volume] second u + second v := by
  have hh (i j) := Sobolev.HasWeakDeriv.eq_of_source
    ((Hs.localSobolev (u+v)).weak (secondIndex i j))
    (Sobolev.HasWeakDeriv.add ((Hs.localSobolev u).weak (secondIndex i j))
      ((Hs.localSobolev v).weak (secondIndex i j))) (Hs.repr_add u v)
  rw [← vol_top]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with x hx
  exact PiLp.ext fun i => PiLp.ext (hx i)

theorem second_smul (t : ℝ) (u : Domain) : second (t • u) =ᵐ[volume] t • second u := by
  have hh (i j) := Sobolev.HasWeakDeriv.eq_of_source
    ((Hs.localSobolev (t • u)).weak (secondIndex i j))
    (Sobolev.HasWeakDeriv.smul ((Hs.localSobolev u).weak (secondIndex i j)) t)
    (Hs.repr_smul t u)
  rw [← vol_top]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with x hx
  exact PiLp.ext fun i => PiLp.ext (hx i)

def graph : Submodule ℝ (WithLp 1 (Domain × Lp Hessian 4 (volume : Measure X))) where
  carrier := {z | ⇑z.snd =ᵐ[volume] second z.fst}
  zero_mem' := by
    have hz : second 0 =ᵐ[volume] 0 := by simpa only [zero_smul] using second_smul 0 0
    exact (Lp.coeFn_zero _ _ _).trans hz.symm
  add_mem' {u v} hu hv := by
    change ⇑u.snd =ᵐ[volume] second u.fst at hu
    change ⇑v.snd =ᵐ[volume] second v.fst at hv
    exact (Lp.coeFn_add u.snd v.snd).trans ((hu.add hv).trans (second_add u.fst v.fst).symm)
  smul_mem' t u hu := by
    change ⇑u.snd =ᵐ[volume] second u.fst at hu
    exact (Lp.coeFn_smul t u.snd).trans ((hu.const_smul t).trans (second_smul t u.fst).symm)

abbrev XSpace := ↥graph

abbrev YSpace := ↥((SourceReading.standard (volume : Measure X)).graph weight)

def reprX (u : XSpace) := Hs.repr u.val.fst

def reprY (u : YSpace) : X → ℝ := u.val.snd

theorem x_ext {u v : XSpace} (he : reprX u =ᵐ[volume] reprX v) : u = v := by
  have hf : u.val.fst = v.val.fst := Hs.ext (ae_restrict_of_ae he)
  refine Subtype.ext ((WithLp.equiv _ _).injective (Prod.ext hf (Lp.ext ?_)))
  have hu : ⇑u.val.snd =ᵐ[volume] second u.val.fst := u.property
  exact hu.trans (by rw [hf]; exact EventuallyEq.symm v.property)

theorem x_norm (u : XSpace) : ‖u‖ₑ = euclideanXNorm (reprX u) := by
  have he : ⇑u.val.snd =ᵐ[volume] second u.val.fst := u.property
  change ‖u.val‖ₑ = _
  rw [← ofReal_norm,WithLp.prod_norm_eq_of_L1,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm u.val.snd,
    Lp.enorm_def,eLpNorm_congr_ae he,Hs.norm_eq,ENNReal.ofReal_toReal (Hs.mem u.val.fst).2.ne]
  rfl

theorem x_iff {v : X → ℝ} : EuclideanX v ↔ ∃ u : XSpace, reprX u =ᵐ[volume] v := by
  constructor
  · rintro ⟨hv,hh⟩
    let x := hv.toHs ℝ
    have he : Hs.repr x =ᵐ[volume] v := by simpa only [vol_top] using hv.repr_toHs ℝ
    have hz := hh.coeFn_toLp.trans (hessian_congr (Hs.localSobolev x) he).symm
    exact ⟨⟨WithLp.toLp 1 (x,hh.toLp _),hz⟩,he⟩
  rintro ⟨u,hu⟩
  have he : ⇑u.val.snd =ᵐ[volume] second u.val.fst := u.property
  exact ⟨(Hs.mem u.val.fst).congr (ae_restrict_of_ae hu),
    (Lp.memLp u.val.snd).ae_eq (he.trans (hessian_congr (Hs.localSobolev u.val.fst) hu))⟩

theorem y_ext {u v : YSpace} (he : reprY u =ᵐ[volume] reprY v) : u = v :=
  (SourceReading.standard _).unique weight he

theorem y_agree (u : YSpace) : ⇑u.val.fst =ᵐ[volume] fun x => weight x * reprY u x :=
  u.property

theorem y_norm (u : YSpace) : ‖u‖ₑ = euclideanYNorm (reprY u) := by
  rw [(SourceReading.standard _).norm_eq weight u,Lp.enorm_def,Lp.enorm_def,
    eLpNorm_congr_ae (y_agree u)]
  rfl

theorem y_iff {v : X → ℝ} : EuclideanY v ↔ ∃ u : YSpace, reprY u =ᵐ[volume] v := by
  constructor
  · rintro ⟨hf,hv⟩
    refine ⟨⟨WithLp.toLp 1 (hf.toLp _,hv.toLp _),?_⟩,hv.coeFn_toLp⟩
    exact hf.coeFn_toLp.trans (hv.coeFn_toLp.symm.mono fun p hp => congrArg (weight p * ·) hp)
  rintro ⟨u,hu⟩
  exact ⟨(Lp.memLp u.val.fst).ae_eq ((y_agree u).trans
    (hu.mono fun p hp => congrArg (weight p * ·) hp)),(Lp.memLp _).ae_eq hu⟩

end EuclideanClasses
end Curvature.Weighted.Elliptic
