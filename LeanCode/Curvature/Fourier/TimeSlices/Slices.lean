import Curvature.Fourier.TimeSlices.Representative
import Curvature.Fourier.TimeSlices.Weak

/-!
# Weak derivatives on a slab and its slices

Lemma 4.47 (`st:fourier:weak-slices`). Spatial differentiation
works on any open time set, including the empty set. The time
test identity is an equality in the full spatial Bochner space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Sobolev (HasWeakDeriv testD test_integral_eq)
open Fourier.ProductL2 (slice slice_mem coe_slice)
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {U : Opens A} {V : Opens B}

section Swap
variable [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {μ : Measure A} {ν : Measure B} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : A × B → E} {d : A}


omit [CompleteSpace E] in
theorem swap_weak {z : A × B} (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (hg : MemLp g 2 ((μ.restrict U).prod (ν.restrict V)))
    (h : HasWeakDeriv (μ.prod ν) (rectangle U V) [z] f g) :
    HasWeakDeriv (ν.prod μ) (rectangle V U) [z.swap] (f ∘ Prod.swap) (g ∘ Prod.swap) := by
  have ha := mem_swap hf
  have hb := mem_swap hg
  rw [← rectangle_measure] at ha hb
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num)),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hb.locallyIntegrable (by norm_num)),?_⟩
  intro φ
  have hh := h.equation (swapTest φ)
  have he (t : A × B) : swapTest φ t = φ t.swap := rfl
  simp only [he,swapTest_derivative] at hh
  simp only [Function.comp_apply]
  rw [← integral_prod_swap (μ := ν) (ν := μ) (fun u => φ u • g (Prod.swap u)),
    ← integral_prod_swap (μ := ν) (ν := μ) (fun u => testD [z.swap] φ u • f (Prod.swap u))]
  exact hh

end Swap

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {f g : ℝ × Sobolev.Domain m → E}

def slab (I : Opens ℝ) (m : ℕ) : Opens (ℝ × Sobolev.Domain m) :=
  rectangle I ⊤

theorem weak_space_slices {I : Opens ℝ}
    (hf : MemLp f 2 ((volume.restrict I).prod volume))
    (hg : MemLp g 2 ((volume.restrict I).prod volume))
    (hs : StronglyMeasurable f) (ht : StronglyMeasurable g) (d : Sobolev.Domain m) :
    HasWeakDeriv volume (slab I m) [(0,d)] f g ↔
      ∀ᵐ r ∂volume.restrict I, HasWeakDeriv volume ⊤ [d]
        (fun y => f (r,y)) (fun y => g (r,y)) := by
  let V : Opens (Sobolev.Domain m) := ⊤
  letI : SeparableSpace (Lp ℝ 2 (volume.restrict (V : Set (Sobolev.Domain m)))) := by
    rw [show (V : Set (Sobolev.Domain m)) = univ by rfl,Measure.restrict_univ]
    exact (separable_euclidean_L2 m ℝ).1
  letI := (separable_interval_L2 (I : Set ℝ) ℝ).1
  have he : (volume : Measure (Sobolev.Domain m)).restrict V = volume := Measure.restrict_univ
  have hf' : MemLp f 2 ((volume.restrict I).prod (volume.restrict V)) := by rwa [he]
  have hg' : MemLp g 2 ((volume.restrict I).prod (volume.restrict V)) := by rwa [he]
  have hh := weak_iff_section (d := d) (mem_swap hf') (mem_swap hg')
    (hs.comp_measurable measurable_swap) (ht.comp_measurable measurable_swap)
  exact ⟨fun h => hh.mp (swap_weak hf' hg' h),
    fun h => swap_weak (mem_swap hf') (mem_swap hg') (hh.mpr h)⟩

theorem weak_time_slices {a b : ℝ}
    (hf : MemLp f 2 ((length a b).prod volume))
    (hg : MemLp g 2 ((length a b).prod volume))
    (hs : StronglyMeasurable f) (ht : StronglyMeasurable g) :
    HasWeakDeriv volume (slab (window a b) m) [(1,0)] f g ↔ WeakTime a b
      (slice volume f) (slice volume g) := by
  let U := window a b
  let V : Opens (Sobolev.Domain m) := ⊤
  letI : SeparableSpace (Lp ℝ 2 (volume.restrict (V : Set (Sobolev.Domain m)))) := by
    rw [show (V : Set (Sobolev.Domain m)) = univ by rfl,Measure.restrict_univ]
    exact (separable_euclidean_L2 m ℝ).1
  letI := (separable_interval_L2 (U : Set ℝ) ℝ).1
  have he : (volume : Measure (Sobolev.Domain m)).restrict V = volume := Measure.restrict_univ
  have hf' : MemLp f 2 ((volume.restrict U).prod (volume.restrict V)) := by rw [he]; exact hf
  have hg' : MemLp g 2 ((volume.restrict U).prod (volume.restrict V)) := by rw [he]; exact hg
  refine (weak_iff_class (d := 1) hf' hg' hs ht).trans ?_
  unfold WeakTime testClass
  simp only [U,testD_time]
  refine forall_congr' fun φ => ?_
  rw [eq_comm,neg_eq_iff_eq_neg,he]
  rfl

end Curvature.Fourier.TimeSlices
