import Curvature.Wave.SobolevEnergy.Basic
import Curvature.Analysis.MixedProduct.Within
import Curvature.Analysis.TimeDerivative

/-!
# Mixed derivatives on a closed Euclidean slab

For `st:fm020-2:time-multipliers`, take direction zero to be the time
direction. Differentiate the full ambient jet within the slab. The step
identity in the interior extends by continuity to both caps. This gives
the time derivative of each spatial derivative without any hypothesis
on a chosen extension outside the interval.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {a : Point d → E}

def slabAxis : Fin (d+1) → Point d :=
  Fin.cons (α := fun _ => Point d) (1,0) (fun i => (0,axis i))

def mixedPartial (T : ℝ) (γ : MultiIndex (d+1)) (a : Point d → E) :=
  Mixed.derivsWithin slabAxis γ a (slab T)

/-- One uniform spatial and temporal bound for each derivative, including
the field itself. No common bound over all orders is required. -/
def BoundedMixed (T : ℝ) (a : Point d → E) : Prop :=
  ∀ γ, ∃ M : ℝ, ∀ p ∈ slab T, ‖mixedPartial T γ a p‖ ≤ M

def timePartial (T : ℝ) (k : ℕ) (a : Point d → E) (p : Point d) :=
  iteratedDerivWithin k (fun s => a (s,p.2)) (Icc 0 T) p.1

theorem slab_uniqueDiff (hT : 0 < T) : UniqueDiffOn ℝ (slab (d := d) T) := by
  have he : slab (d := d) T = Icc 0 T ×ˢ univ := by ext; simp [slab]
  rw [he]
  exact (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ

theorem slab_closure (hT : 0 < T) : slab (d := d) T ⊆ closure (interior (slab T)) := by
  have he : slab (d := d) T = Mixed.slab 0 T univ univ := by ext; simp [slab, Mixed.slab]
  rw [he]
  exact Mixed.slab_subset_closure_interior hT isOpen_univ isOpen_univ

@[simp] theorem mixedPartial_zero (T : ℝ) (a : Point d → E) : mixedPartial T 0 a = a := by
  have hw : Mixed.word (0 : MultiIndex (d+1)) = [] := by
    apply List.length_eq_zero_iff.mp
    simp [Mixed.word, List.length_flatMap]
  funext p
  unfold mixedPartial Mixed.derivsWithin
  rw [hw, List.map_nil]
  rfl

private theorem mixed_step_of_smooth (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T))
    (γ : MultiIndex (d+1)) (i : Fin (d+1))
    (hg : ContDiffOn ℝ ∞ (mixedPartial T γ a) (slab T)) :
    EqOn (mixedPartial T (γ + Mixed.unitIndex i) a)
      (fun p => fderivWithin ℝ (mixedPartial T γ a) (slab T) p (slabAxis i)) (slab T) := by
  have hu := slab_uniqueDiff (d := d) hT
  have hd := (hg.fderivWithin hu (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := slabAxis i))
  refine EqOn.of_subset_closure ?_ (Mixed.continuousOn_derivsWithin _ _ hu ha)
    hd.continuousOn interior_subset (slab_closure hT)
  intro x hx
  have hn := mem_interior_iff_mem_nhds.mp hx
  have he : mixedPartial T γ a =ᶠ[𝓝 x] Mixed.derivs slabAxis γ a :=
    (isOpen_interior.eventually_mem hx).mono fun _ hy =>
      Mixed.derivsWithin_eq _ _ hu ha hy
  dsimp only
  rw [fderivWithin_of_mem_nhds hn, he.fderiv_eq]
  refine (Mixed.derivsWithin_eq _ _ hu ha hx).trans ?_
  exact Mixed.derivs_step _ (ha.mono interior_subset) isOpen_interior _ _ hx

theorem smooth_mixedPartial (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T))
    (γ : MultiIndex (d+1)) : ContDiffOn ℝ ∞ (mixedPartial T γ a) (slab T) := by
  induction γ using Mixed.index_induction with
  | base => rwa [mixedPartial_zero]
  | step γ i ih =>
    exact ((ih.fderivWithin (slab_uniqueDiff hT) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      contDiffOn_const).congr (mixed_step_of_smooth hT ha γ i ih)

theorem mixedPartial_step (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T))
    (γ : MultiIndex (d+1)) (i : Fin (d+1)) {p : Point d} (hp : p ∈ slab T) :
    mixedPartial T (γ + Mixed.unitIndex i) a p =
      fderivWithin ℝ (mixedPartial T γ a) (slab T) p (slabAxis i) :=
  mixed_step_of_smooth hT ha γ i (smooth_mixedPartial hT ha γ) hp

/-- Combine a temporal order and a spatial multi-index. -/
def mixedIndex (k : ℕ) (α : MultiIndex d) : MultiIndex (d+1) :=
  Fin.cons (α := fun _ => ℕ) k α

@[simp] theorem mixedIndex_zero : mixedIndex 0 (0 : MultiIndex d) = 0 := by
  funext i
  cases i using Fin.cases <;> simp [mixedIndex]

theorem mixedIndex_time (k : ℕ) (α : MultiIndex d) :
    mixedIndex (k+1) α = mixedIndex k α + Mixed.unitIndex 0 := by
  funext i
  cases i using Fin.cases <;> simp [mixedIndex, Mixed.unitIndex]

theorem mixedIndex_space (k : ℕ) (α : MultiIndex d) (i : Fin d) :
    mixedIndex k (α + Mixed.unitIndex i) = mixedIndex k α + Mixed.unitIndex i.succ := by
  funext j
  cases j using Fin.cases <;> simp [mixedIndex, Mixed.unitIndex, Pi.single_apply]

theorem mixedIndex_sum (k : ℕ) (α : MultiIndex d) :
    ∑ i, mixedIndex k α i = k + ∑ i, α i := by
  rw [Fin.sum_univ_succ]
  simp [mixedIndex]

theorem mixedPartial_time (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T))
    (k : ℕ) (α : MultiIndex d) (ht : t ∈ Icc 0 T) (x : Eucl d) :
    HasDerivWithinAt (fun s => mixedPartial T (mixedIndex k α) a (s,x))
      (mixedPartial T (mixedIndex (k+1) α) a (t,x)) (Icc 0 T) t := by
  have hp : (t,x) ∈ slab T := ht
  have hd := ((smooth_mixedPartial hT ha (mixedIndex k α)).differentiableOn
    (by simp) _ hp).hasFDerivWithinAt
  rw [mixedIndex_time, mixedPartial_step hT ha _ _ hp]
  exact hd.comp_hasDerivWithinAt t
    (((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt)
    (fun s hs => hs)

theorem timePartial_eq (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T))
    (k : ℕ) : EqOn (timePartial T k a) (mixedPartial T (mixedIndex k 0) a) (slab T) := by
  induction k with
  | zero => intro p _; simp [timePartial]
  | succ k ih =>
    rintro ⟨t,x⟩ ht
    have he := (mixedPartial_time hT ha k 0 ht x).congr_of_mem
      (f₁ := fun s => timePartial T k a (s,x)) (fun s hs => ih (show (s,x) ∈ slab T from hs)) ht
    unfold timePartial
    rw [iteratedDerivWithin_succ]
    exact he.derivWithin (uniqueDiffOn_Icc hT _ ht)

theorem smooth_timePartial (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T)) (k : ℕ) :
    ContDiffOn ℝ ∞ (timePartial T k a) (slab T) :=
  (smooth_mixedPartial hT ha _).congr (timePartial_eq hT ha k)

theorem smooth_slice (ha : ContDiffOn ℝ ∞ a (slab T)) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (fun x => a (t,x)) :=
  contDiffOn_univ.mp (ha.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ht))

/-- Commutation with fixed-time Cartesian derivatives, also at both caps. -/
theorem mixedPartial_slice (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T))
    (k : ℕ) (α : MultiIndex d) (ht : t ∈ Icc 0 T) (x : Eucl d) :
    Mixed.derivs axis α (fun y => timePartial T k a (t,y)) x =
      mixedPartial T (mixedIndex k α) a (t,x) := by
  induction α using Mixed.index_induction generalizing x with
  | base =>
    rw [Mixed.derivs_zero]
    exact timePartial_eq hT ha k (show (t,x) ∈ slab T from ht)
  | step α i ih =>
    have hp : (t,x) ∈ slab T := ht
    have hs := smooth_slice (smooth_timePartial hT ha k) ht
    have hd := ((smooth_mixedPartial hT ha (mixedIndex k α)).differentiableOn
      (by simp) _ hp).hasFDerivWithinAt.comp_hasFDerivAt x
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x) (.of_forall fun _ => ht)
    rw [Mixed.derivs_step axis hs.contDiffOn isOpen_univ α i (mem_univ x),
      mixedIndex_space, mixedPartial_step hT ha _ _ hp, funext ih]
    exact congrArg (fun A : Eucl d →L[ℝ] E => A (axis i)) hd.fderiv

end Curvature.Wave
