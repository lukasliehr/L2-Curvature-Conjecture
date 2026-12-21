import Curvature.Wave.Centered.Reflection

/-!
# Smooth two-sided evolution with data in the middle

In Lemma 27.20 first solve backwards to compute the datum at time
−T. Solve forward from this datum for time 2T. Uniqueness on the
first half restores the prescribed data at time zero. This uses a
single smooth solution across zero.

See `st:einstein-b:local-linear`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ}
open Sobolev (axis)

namespace Centered

variable {r : ℝ} (h : Centered S T lam Λ r)

def openSlab (T : ℝ) : Set (Point d) := Ioo (-T) T ×ˢ univ

def translate (T : ℝ) (p : Point d) : Point d := (p.1 + T,p.2)

private theorem translate_mem {p : Point d} (hp : p ∈ openSlab T) :
    translate T p ∈ interior (slab (2*T)) := by
  have hh : Ioo (0:ℝ) (2*T) ×ˢ (univ : Set (Eucl d)) ⊆ slab (2*T) :=
    fun _ hx => ⟨hx.1.1.le,hx.1.2.le⟩
  apply interior_maximal hh (isOpen_Ioo.prod isOpen_univ)
  exact ⟨⟨by change 0 < p.1 + T; linarith [hp.1.1],
    by change p.1 + T < 2*T; linarith [hp.1.2]⟩,trivial⟩

private theorem translated_equation {u : Point d → Eucl q}
    (hu : ContDiffOn ℝ ∞ u (slab (2*T))) (he : (S.shift T).Solves (2*T) (slab (2*T)) u 0)
    {p : Point d} (hp : p ∈ openSlab T) :
    S.A₀ p (fderiv ℝ (u ∘ translate T) p (1,0)) +
      (∑ j, S.A j p (fderiv ℝ (u ∘ translate T) p (0,axis j))) +
        S.B p ((u ∘ translate T) p) = 0 := by
  let z := translate T p
  have hm := mem_interior_iff_mem_nhds.mp (translate_mem hp)
  have hz : z ∈ slab (2*T) := interior_subset (translate_mem hp)
  have hc : HasFDerivAt (translate (d := d) T) (ContinuousLinearMap.id ℝ _) p := by
    have H := (hasFDerivAt_id (𝕜 := ℝ) p).add_const ((T,0) : Point d)
    have he : translate (d := d) T = fun x => x + (T,0) := by ext <;> simp [translate]
    rw [he]
    exact H
  have hd := ((hu.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt.comp p hc
  have hu' := hu.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have hT : 0 < T := by linarith [hp.1.1,hp.1.2]
  have hdt : dt (2*T) u z = fderiv ℝ (u ∘ translate T) p (1,0) := by
    rw [dt,(Regular.time_from_slab hu' hz).derivWithin (uniqueDiffOn_Icc (by positivity) _ hz),
      fderivWithin_of_mem_nhds hm,hd.fderiv]
    rfl
  have hdx (j : Fin d) : dx u j z = fderiv ℝ (u ∘ translate T) p (0,axis j) := by
    erw [dx,(Regular.space_from_slab hu' hz (axis j)).deriv,
      fderivWithin_of_mem_nhds hm,hd.fderiv]
    rfl
  have H := he z hz
  simp only [hdt,hdx] at H
  simp only [System.shift,z,translate,add_sub_cancel_right,Prod.mk.eta,
    Pi.zero_apply,Function.comp_apply] at H ⊢
  exact H

include h in
theorem solve [NeZero d] {a : Eucl d → Eucl q}
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ x, r ≤ ‖x‖ → a x = 0) :
    ∃ U : Point d → Eucl q, ContDiffOn ℝ ∞ U (openSlab T) ∧ (∀ x, U (0,x) = a x) ∧
      ∀ p ∈ openSlab T, S.A₀ p (fderiv ℝ U p (1,0)) +
        (∑ j, S.A j p (fderiv ℝ U p (0,axis j))) + S.B p (U p) = 0 := by
  have hT := h.time
  obtain ⟨v,hv,hv',hv₀,hvs,_⟩ := h.backward.euclidean_smooth (F := 0)
    ha contDiffOn_const ha0 (fun _ _ _ _ => rfl)
  have ht := right_mem_Icc.mpr hT.le
  have hvT := smooth_slice hv ht
  obtain ⟨u,hu,hu',hu₀,_⟩ := (h.shift (L := 2*T) (by positivity) le_rfl).euclidean_smooth
    (F := 0) hvT contDiffOn_const (hvs T ht) (fun _ _ _ _ => rfl)
  refine ⟨u ∘ translate T, hu.comp
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
    (fun _ hp => interior_subset (translate_mem hp)),?_,fun _ hp => translated_equation hu hu' hp⟩
  intro x
  simpa only [Function.comp_apply,translate,zero_add] using
    (h.middle hu hu' hv hv' hu₀ x).trans (hv₀ x)

end Centered
end Curvature.Wave
