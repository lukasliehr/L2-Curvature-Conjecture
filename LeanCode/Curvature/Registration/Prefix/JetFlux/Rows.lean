import Curvature.Registration.Prefix.Trace.Components
import Curvature.ScalarRegion.Setting.Projection

/-!
# Recovering the missing row from the Lorentz trace

Lemma 130.14 (`jet:flux`). In the adapted frame use the three
projections of the spatial vectors onto the screen. The formulas
are purely algebraic, with the remaining ordered slots arbitrary.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.JetFlux
open ScalarRegion (projection)

def spatial (n : Spatial → ℝ) (f : Slot → ℝ) := ∑ i, n i * f i.succ

def along (n : Spatial → ℝ) (f : Slot → ℝ) := f 0 + spatial n f

def screen (n : Spatial → ℝ) (f : Slot → ℝ) (i : Spatial) :=
  projection n (fun j => f j.succ) i

def signed (B : Slot → Slot → ℝ) := -B 0 0 + ∑ i : Spatial, B i.succ i.succ

variable {n : Spatial → ℝ} (hn : ∑ i, n i ^ 2 = 1)

include hn in
theorem normal_entry (i : Spatial) : |n i| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow,← hn]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

include hn in
theorem spatial_bound {a : ℝ} {f : Slot → ℝ} (hf : ∀ i : Spatial, |f i.succ| ≤ a) :
    |spatial n f| ≤ 3*a := by
  have he (i : Spatial) : |n i * f i.succ| ≤ a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (normal_entry hn i)).trans (hf i)
  simpa only [spatial,Spatial,Fintype.card_fin,Nat.cast_ofNat] using JetTrace.sum_bound he

include hn in
theorem along_bound {a : ℝ} {f : Slot → ℝ} (hf : ∀ i, |f i| ≤ a) :
    |along n f| ≤ 4*a := by
  refine (abs_add_le _ _).trans ((add_le_add (hf 0) (spatial_bound hn (fun i => hf i.succ))).trans_eq ?_)
  ring

include hn in
theorem screen_bound {a : ℝ} {f : Slot → ℝ} (hf : ∀ i, |f i| ≤ a) (i : Spatial) :
    |screen n f i| ≤ 4*a := by
  change |f i.succ - n i * spatial n f| ≤ _
  refine (abs_sub _ _).trans ((add_le_add (hf i.succ) ?_).trans_eq
    (show a + 3*a = 4*a by ring))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (normal_entry hn i)).trans
    (spatial_bound hn (fun k => hf k.succ))

theorem along_sub (n : Spatial → ℝ) (f g : Slot → ℝ) :
    along n (f - g) = along n f - along n g := by
  simp only [along,spatial,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

theorem screen_sub (n : Spatial → ℝ) (f g : Slot → ℝ) (i : Spatial) :
    screen n (f - g) i = screen n f i - screen n g i := by
  simp only [screen,projection,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

variable (n : Spatial → ℝ) (B : Slot → Slot → ℝ)

/-- The missing contraction B(N,L) is obtained directly from the
trace and the projected rows. No local choice of basis is required. -/
theorem normal_formula :
    spatial n (fun a => along n (B a)) =
      signed B + along n (fun a => B a 0) -
        ∑ i : Spatial, screen n (fun a => B a i.succ) i := by
  simp only [signed,along,spatial,screen,projection,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty]
  ring

theorem row_along :
    along n (fun a => along n (B a)) = along n (fun b => along n (fun a => B a b)) := by
  simp only [along,spatial,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  ring

theorem row_screen (i : Spatial) :
    screen n (fun a => along n (B a)) i = along n (fun b => screen n (fun a => B a b) i) := by
  simp only [along,spatial,screen,projection,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  ring

theorem row_bound (hn : ∑ i, n i ^ 2 = 1) {J D : ℝ} (ht : |signed B| ≤ J)
    (hl : ∀ b, |along n (fun a => B a b)| ≤ D)
    (hp : ∀ b i, |screen n (fun a => B a b) i| ≤ D) (a : Slot) :
    |along n (B a)| ≤ 8*D + J := by
  let f := fun a => along n (B a)
  have he : |∑ i : Spatial, screen n (fun a => B a i.succ) i| ≤ 3*D := by
    simpa only [Spatial,Fintype.card_fin,Nat.cast_ofNat] using JetTrace.sum_bound (fun i : Spatial => hp i.succ i)
  have hv : |spatial n f| ≤ J+4*D := by
    rw [show spatial n f = _ from normal_formula n B]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ht (hl 0))) he).trans_eq ?_)
    ring
  change |f a| ≤ _
  cases a using Fin.cases with
  | zero =>
    have hh : |along n f| ≤ 4*D := (congrArg abs (row_along n B)).trans_le (along_bound hn hl)
    rw [show f 0 = along n f - spatial n f from (add_sub_cancel_right _ _).symm]
    exact (abs_sub _ _).trans ((add_le_add hh hv).trans_eq (by ring))
  | succ i =>
    have hh : |screen n f i| ≤ 4*D :=
      (congrArg abs (row_screen n B i)).trans_le (along_bound hn (fun b => hp b i))
    rw [show f i.succ = screen n f i + n i * spatial n f from (sub_add_cancel _ _).symm]
    refine (abs_add_le _ _).trans ((add_le_add hh ?_).trans_eq (show 4*D+(J+4*D) = _ by ring))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (normal_entry hn i)).trans hv

end Curvature.Registration.Prefix.JetFlux
