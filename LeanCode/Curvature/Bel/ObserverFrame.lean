import Curvature.Bel.Conventions
import Curvature.Geometry.ObserverComparison.Vectors

/-!
# Oriented observer frames with a specified spatial normal

Lemma 19.3 (`st:fm021-1:observer-frame`). Reflection in the spatial
hyperplane perpendicular to the difference of two unit vectors takes
one to the other. It leaves the observer fixed. Adjust the determinant
sign only in the first spatial direction.
-/

open Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel

section Fibre

open Observer

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} {b : Basis Slot ℝ V}

theorem orient_frame (hb : LorentzFrame g b 0) (o : Orientation ℝ V Slot) :
    ∃ c : Basis Slot ℝ V, c 0 = b 0 ∧ c 3 = b 3 ∧ LorentzFrame g c 0 ∧ c.orientation = o := by
  rcases b.orientation_eq_or_eq_neg o with rfl | he
  · exact ⟨b,rfl,rfl,hb,rfl⟩
  let c := b.unitsSMul (Function.update 1 1 (-1))
  have h (i : Slot) : c i = if i = 1 then -b i else b i := by
    by_cases hi : i = 1 <;> simp [c,Basis.unitsSMul_apply,hi]
  refine ⟨c,by simp [h],by simp [h],?_,(b.orientation_neg_single 1).trans he.symm⟩
  intro i j
  rw [h,h]
  by_cases hi : i = 1 <;> by_cases hj : j = 1 <;>
    simp [hi,hj,hb _ _,Ne.symm]

theorem adapt_normal (hb : LorentzFrame g b 0) (hs : ∀ x y, g x y = g y x)
    {N : V} (hn : g N N = 1) (ho : g (b 0) N = 0) :
    ∃ c : Basis Slot ℝ V, c 0 = b 0 ∧ c 3 = N ∧ LorentzFrame g c 0 := by
  by_cases he : b 3 = N
  · exact ⟨b,rfl,he,hb⟩
  let w := b 3 - N
  have hw : g w (b 0) = 0 := by rw [hs]; simp [w,hb 0 3,ho]
  have hw' : g w w ≠ 0 := by
    have hp := hb.ortho.pos (sub_ne_zero.mpr he)
    change 0 < form g (b 0) w w at hp
    rw [form_apply,hw,mul_zero,add_zero] at hp
    exact hp.ne'
  have ha : g w w = 2 * g w (b 3) := by
    rw [show w = b 3 - N from rfl,map_sub (g (b 3 - N)),hs (b 3 - N) (b 3),
      hs (b 3 - N) N,map_sub,map_sub,hn,hs N (b 3)]
    norm_num +decide [hb 3 3]
    ring
  let P := LinearEquiv.ofInvolutive (reflect g w) (reflect_involutive hw')
  refine ⟨b.map P,?_,?_,fun i j => (reflect_isometry hs hw' (b i) (b j)).trans (hb i j)⟩
  · change reflect g w (b 0) = b 0
    rw [reflect_apply,hw,mul_zero,zero_smul,sub_zero]
  · change reflect g w (b 3) = N
    rw [reflect_apply,div_mul_eq_mul_div,← ha, div_self hw',one_smul]
    exact sub_sub_cancel _ _

end Fibre

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {o : DivCurl.TimeOrientation I g} {p : M} {T S N : TangentSpace I p}

theorem exists_futureUnit (hg : IsLorentzian I g) (o : DivCurl.TimeOrientation I g) (p : M) :
    ∃ T : TangentSpace I p, FutureUnit o T := by
  obtain ⟨T,ht,hf,_⟩ := future_component hg o p
  exact ⟨T,hf,ht⟩

theorem FutureUnit.exists_frame (ht : FutureUnit o T) (hg : IsLorentzian I g)
    (hd : finrank ℝ E = 4) (w : Orientation ℝ (TangentSpace I p) Slot) :
    ∃ b : Basis Slot ℝ (TangentSpace I p), TFrame o w T b := by
  obtain ⟨_,hb⟩ := lorentz_frame hg hd p
  obtain ⟨c,hc,hc'⟩ := hb.adapt (hg.symm p) ht.2
  obtain ⟨b,he,_,hf,ho⟩ := orient_frame hc' w
  exact ⟨b,ht,he.trans hc,hf,ho⟩

theorem FutureUnit.exists_frame_normal (ht : FutureUnit o T) (hg : IsLorentzian I g)
    (hd : finrank ℝ E = 4) (w : Orientation ℝ (TangentSpace I p) Slot)
    (hn : g p N N = 1) (ho : g p T N = 0) :
    ∃ b : Basis Slot ℝ (TangentSpace I p), TFrame o w T b ∧ b 3 = N := by
  obtain ⟨_,hb⟩ := lorentz_frame hg hd p
  obtain ⟨c,hc,hc'⟩ := hb.adapt (hg.symm p) ht.2
  obtain ⟨a,hat,han,ha⟩ := adapt_normal hc' (hg.symm p) hn (hc.symm ▸ ho)
  obtain ⟨b,hbt,hbn,hf,hw⟩ := orient_frame ha w
  exact ⟨b,⟨ht,hbt.trans (hat.trans hc),hf,hw⟩,hbn.trans han⟩

theorem FutureUnit.negative (ht : FutureUnit o T) (hg : IsLorentzian I g)
    (hs : FutureUnit o S) : g p T S < 0 := by
  have hp : IsPreconnected {X | o.future p X} := by
    obtain ⟨_,_,_,he⟩ := future_component hg o p
    rw [he]
    exact isPreconnected_connectedComponentIn
  obtain ⟨_,_,href⟩ := unit_reference o p
  exact hp.gt_of_ne (g p T).continuous.continuousOn
    (fun X hX => timelike_pair_ne hg ht.2 ((href X).mp hX).1)
    ⟨T,ht.1,ht.2.trans_lt neg_one_lt_zero⟩ hs.1

theorem FutureUnit.causal (ht : FutureUnit o T) (hg : IsLorentzian I g) :
    FutureCausal o T :=
  ⟨(causal_iff T).mpr (.inr (ht.2.trans_lt neg_one_lt_zero)), fun _ => ht.negative hg⟩

theorem FutureUnit.comparison (ht : FutureUnit o T) (hg : IsLorentzian I g)
    (hs : FutureUnit o S) :
    1 ≤ -g p T S ∧ FutureCausal o T ∧ FutureCausal o S := by
  obtain ⟨_,hb⟩ := hg.frame p
  obtain ⟨_,hc,hc'⟩ := hb.adapt (hg.symm p) hs.2
  exact ⟨hc'.relative_time ht.2 hc (ht.negative hg hs),ht.causal hg,hs.causal hg⟩

end Manifold
end Curvature.Bel
