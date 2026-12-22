import Curvature.Initial.Rectangular.Coordinates

/-!
# Mixed differences with only the eight rectangular partials

For Lemma 62.12 (`st:initial-dd:near-supply:series`) take the
outermost difference in z₂, then the one in z₁, and finally the
one in r. Inner differences are finite linear combinations of
evaluations. No interchange of mixed derivatives is needed.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.Rectangular

open FIO (X)
set_option maxHeartbeats 480000

variable {l L R A t : ℝ} {f g h u : Point → ℂ}
    {i j k : Edge} {y z : ℝ}

def sample (l L t : ℝ) (f : Point → ℂ) (r y z : ℝ) :=
  f (shrink l L t (point r y z))

private theorem radial_bound (hf : Controlled l L R A f) (hg : Controlled l L R A g)
    (hd : Partial l L R 0 f g) (ht : |t| ≤ 1)
    (hm : ∀ r ∈ i.interval, shrink l L t (point r y z) ∈ region l L R) :
    ‖i.act (fun r => sample l L t f r y z)‖ ≤ A * i.weight :=
  i.bound (g := fun r => sample l L t g r y z) ht
    (hf.bound _ (region_subset (hm _ i.stop_mem)))
    (fun _ hr => radial hd (hm _ hr)) (fun _ hr => hg.bound _ (region_subset (hm _ hr)))

private theorem pair_bound (hf : Controlled l L R A f) (hg : Controlled l L R A g)
    (hh : Controlled l L R A h) (hu : Controlled l L R A u)
    (hd : Partial l L R 0 f g) (he : Partial l L R 1 f h) (ha : Partial l L R 0 h u)
    (ht : |t| ≤ 1)
    (hm : ∀ r ∈ i.interval, ∀ y ∈ j.interval, shrink l L t (point r y z) ∈ region l L R) :
    ‖j.act (fun y => i.act (fun r => sample l L t f r y z))‖ ≤ A * i.weight * j.weight := by
  refine j.bound (g := fun y => i.act (fun r => sample l L t h r y z)) ht
    (radial_bound hf hg hd ht (fun r hr => hm r hr _ j.stop_mem)) ?_
    (fun _ hy => radial_bound hh hu ha ht (fun r hr => hm r hr _ hy))
  intro y hy
  exact i.derivative (fun r hr => first he (hm _ hr _ hy))

theorem contracted_bound (hf : Bounds l L R A f) (ht : |t| ≤ 1)
    (hm : ∀ r ∈ i.interval, ∀ y ∈ j.interval, ∀ z ∈ k.interval,
      shrink l L t (point r y z) ∈ region l L R) :
    ‖mixed i j k (sample l L t f)‖ ≤ A * i.weight * j.weight * k.weight := by
  refine k.bound (g := fun z => j.act (fun y => i.act (fun r => sample l L t hf.z₂ r y z))) ht
    (pair_bound hf.value hf.br hf.bz₁ hf.brz₁ hf.dr hf.dz₁ hf.drz₁ ht
      (fun r hr y hy => hm r hr y hy _ k.stop_mem)) ?_
    (fun z hz => pair_bound hf.bz₂ hf.brz₂ hf.bz₁z₂ hf.brz₁z₂ hf.drz₂ hf.dz₁z₂
      hf.drz₁z₂ ht (fun r hr y hy => hm r hr y hy z hz))
  intro z hz
  exact j.derivative (fun y hy => i.derivative (fun r hr => second hf.dz₂ (hm r hr y hy z hz)))

theorem mixed_bound (hL : 0 < L) (hR : 0 < R) (hf : Bounds l L R A f)
    (hm : ∀ r ∈ i.interval, ∀ y ∈ j.interval, ∀ z ∈ k.interval, point r y z ∈ box l L R) :
    ‖mixed i j k (fun r y z => f (point r y z))‖ ≤ A * i.weight * j.weight * k.weight := by
  have he : Tendsto (fun t => mixed i j k (sample l L t f)) (𝓝[<] (1:ℝ))
      (𝓝 (mixed i j k (fun r y z => f (point r y z)))) :=
    mixed_limit i j k fun r hr y hy z hz => shrink_limit hL hR (hm r hr y hy z hz) hf.value
  apply le_of_tendsto he.norm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
  have hu : t ∈ Ioo (0:ℝ) 1 := ⟨ht',ht⟩
  apply contracted_bound hf (by rw [abs_of_pos hu.1]; exact hu.2.le)
  exact fun r hr y hy z hz => shrink_mem hL hR (hm r hr y hy z hz) hu

end Curvature.Initial.Rectangular
