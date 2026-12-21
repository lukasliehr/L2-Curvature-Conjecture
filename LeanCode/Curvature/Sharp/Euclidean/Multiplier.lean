import Curvature.Sharp.Single.Primitive
import Curvature.Sharp.Setting.Mixed
import Curvature.Sobolev.Gradient

/-!
# Real list slab norms and weak slice gradients

The extended multiplier norm only requires the spatial weak
gradient in slab L². No L² assumption is imposed on the value.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp.Euclidean

open Sobolev (Gradient HasWeakGradient)

variable {E : Type*} [NormedAddCommGroup E] {T : ℝ} {u v : ℝ × X → E}
    {g h : ℝ × X → Gradient 2 E}

theorem mixed_congr (hu : u =ᵐ[slab T] v) (p q : ℝ≥0∞) :
    tx T q p u = tx T q p v ∧ xt T p q u = xt T p q v ∧ Q T u = Q T v ∧
    eLpNorm u ⊤ (slab T) = eLpNorm v ⊤ (slab T) ∧
    eLpNorm u 2 (slab T) = eLpNorm v 2 (slab T) :=
  ⟨tx_congr _ _ hu,xt_congr _ _ hu,Q_congr hu,eLpNorm_congr_ae hu,eLpNorm_congr_ae hu⟩

theorem dot {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℝ ι) :
    inner ℝ a b = ∑ i, a i * b i := by
  simp [PiLp.inner_apply,mul_comm]

variable [NormedSpace ℝ E]

structure SliceGradient (T : ℝ) (u : ℝ × X → E) (g : ℝ × X → Gradient 2 E) : Prop where
  mem : MemLp g 2 (slab T)
  weak : ∀ᵐ t ∂time T, HasWeakGradient ⊤ (fun x => u (t,x)) (fun x => g (t,x))

theorem SliceGradient.congr (hg : SliceGradient T u g) (he : u =ᵐ[slab T] v)
    (hh : g =ᵐ[slab T] h) : SliceGradient T v h := by
  refine ⟨hg.mem.ae_eq hh,?_⟩
  filter_upwards [hg.weak,Measure.ae_ae_eq_curry_of_prod he,
    Measure.ae_ae_eq_curry_of_prod hh] with t ht hu hw
  refine ⟨ht.1.congr (ae_restrict_of_ae hu),fun i =>
    (ht.2 i).congr (ae_restrict_of_ae hu) (ae_restrict_of_ae ?_)⟩
  filter_upwards [hw] with x hx using congrArg (fun w : Gradient 2 E => w i) hx

open scoped Classical in
def M (T : ℝ) (u : ℝ × X → E) : ℝ≥0∞ :=
  if H : ∃ g, SliceGradient T u g then eLpNorm H.choose 2 (slab T) + Q T u else ⊤

theorem M_outside (h : ¬∃ g, SliceGradient T u g) : M T u = ⊤ := dif_neg h

variable [CompleteSpace E]

theorem SliceGradient.unique (hg : SliceGradient T u g) (hh : SliceGradient T u h) :
    g =ᵐ[slab T] h := by
  have hm := (hg.mem.sub hh.mem).1
  have he : eLpNorm (g-h) 2 (slab T) = 0 := by
    rw [← tx_two hm,tx]
    refine (eLpNorm_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (eLpNorm_zero ..)
    filter_upwards [hg.weak, hh.weak] with t ht ht'
    have hw := ht.unique ht'
    rw [show (↑(⊤ : Opens X) : Set X) = univ from rfl,Measure.restrict_univ] at hw
    refine (eLpNorm_congr_ae (g := (0 : X → Gradient 2 E)) ?_).trans (eLpNorm_zero ..)
    filter_upwards [hw] with x hx
    change g (t,x) = h (t,x) at hx
    rw [Pi.sub_apply,hx,sub_self,Pi.zero_apply]
  filter_upwards [(eLpNorm_eq_zero_iff hm two_ne_zero).mp he] with z hz
  exact sub_eq_zero.mp hz

theorem M_eq (hg : SliceGradient T u g) : M T u = eLpNorm g 2 (slab T) + Q T u := by
  have hh : ∃ h, SliceGradient T u h := ⟨g,hg⟩
  rw [M,dif_pos hh,eLpNorm_congr_ae (hh.choose_spec.unique hg)]

theorem M_congr (he : u =ᵐ[slab T] v) : M T u = M T v := by
  by_cases hu : ∃ g, SliceGradient T u g
  · obtain ⟨g,hg⟩ := hu
    rw [M_eq hg,M_eq (hg.congr he EventuallyEq.rfl),Q_congr he]
  · rw [M_outside hu,M_outside]
    exact fun ⟨g,hg⟩ => hu ⟨g,hg.congr he.symm EventuallyEq.rfl⟩

end Curvature.Sharp.Euclidean
