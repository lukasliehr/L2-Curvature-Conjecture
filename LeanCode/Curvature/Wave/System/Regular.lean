import Curvature.Wave.System.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Locality of the partial derivatives on the closed slab

Relative openness gives the neighbourhood needed on each spatial line
and within the time interval. No value outside the relative domain is
used for the derivative or its symmetry.
-/

open Filter Metric Set
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {T : ℝ} {D D' : Set (Point d)} {p : Point d}

namespace RelOpen

theorem subset_slab (h : RelOpen T D) : D ⊆ slab T := by
  obtain ⟨O, _, rfl⟩ := h
  exact inter_subset_left

theorem time_mem (h : RelOpen T D) (hp : p ∈ D) : p.1 ∈ Icc 0 T := h.subset_slab hp

theorem eventually_time (h : RelOpen T D) (hp : p ∈ D) :
    ∀ᶠ s in 𝓝[Icc 0 T] p.1, (s, p.2) ∈ D := by
  obtain ⟨O, ho, rfl⟩ := h
  have hc : Continuous (fun t : ℝ => (t, p.2)) := by fun_prop
  have hm : ∀ᶠ s in 𝓝 p.1, (s, p.2) ∈ O := hc.continuousAt.eventually (ho.eventually_mem hp.2)
  filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds] with s hs hO
  exact ⟨hs, hO⟩

theorem eventually_space (h : RelOpen T D) (hp : p ∈ D) (j : Fin d) :
    ∀ᶠ s : ℝ in 𝓝 0, (p.1, p.2 + s • EuclideanSpace.single j 1) ∈ D := by
  obtain ⟨O, ho, rfl⟩ := h
  let c (s : ℝ) : Point d := (p.1, p.2 + s • EuclideanSpace.single j 1)
  have hc : Continuous c := by unfold c; fun_prop
  have hm : c 0 ∈ O := by simpa [c] using hp.2
  exact (hc.continuousAt.eventually (ho.eventually_mem hm)).mono fun _ hs => ⟨hp.1, hs⟩

end RelOpen

namespace Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Point d → E}

theorem mono (hf : Regular T D f) (h : D' ⊆ D) : Regular T D' f where
  cont := hf.cont.mono h
  time p hp := hf.time p (h hp)
  space j p hp := hf.space j p (h hp)
  dt_cont := hf.dt_cont.mono h
  dx_cont j := (hf.dx_cont j).mono h

theorem dt_sub (hf : Regular T D f) (hg : Regular T D g) (ht : 0 < T)
    (ho : RelOpen T D) (hp : p ∈ D) :
    dt T (f - g) p = dt T f p - dt T g p :=
  ((hf.time p hp).sub (hg.time p hp)).derivWithin (uniqueDiffOn_Icc ht _ (ho.time_mem hp))

theorem dx_sub (hf : Regular T D f) (hg : Regular T D g) (hp : p ∈ D) (j : Fin d) :
    dx (f - g) j p = dx f j p - dx g j p :=
  ((hf.space j p hp).sub (hg.space j p hp)).deriv

theorem sub (hf : Regular T D f) (hg : Regular T D g) (ht : 0 < T) (ho : RelOpen T D) :
    Regular T D (f - g) where
  cont := hf.cont.sub hg.cont
  time p hp := by
    rw [hf.dt_sub hg ht ho hp]
    exact (hf.time p hp).sub (hg.time p hp)
  space j p hp := by
    rw [hf.dx_sub hg hp]
    exact (hf.space j p hp).sub (hg.space j p hp)
  dt_cont := (hf.dt_cont.sub hg.dt_cont).congr fun _ hp => hf.dt_sub hg ht ho hp
  dx_cont j := ((hf.dx_cont j).sub (hg.dx_cont j)).congr fun _ hp => hf.dx_sub hg hp j

end Regular

namespace System

variable {S : System d q} {U F V G : Point d → Eucl q}

theorem RegularOn.mono (h : S.RegularOn T D) (ho : RelOpen T D') (hD : D' ⊆ D) :
    S.RegularOn T D' where
  t_pos := h.t_pos
  relative_open := ho
  A₀_reg := h.A₀_reg.mono hD
  A_reg j := (h.A_reg j).mono hD
  B_cont := h.B_cont.mono hD
  A₀_sym p hp := h.A₀_sym p (hD hp)
  A_sym j p hp := h.A_sym j p (hD hp)

theorem Solves.mono (h : S.Solves T D U F) (hD : D' ⊆ D) : S.Solves T D' U F :=
  fun p hp => h p (hD hp)

theorem Solves.sub (hu : S.Solves T D U F) (hv : S.Solves T D V G) (hS : S.RegularOn T D)
    (hU : Regular T D U) (hV : Regular T D V) : S.Solves T D (U - V) (F - G) := by
  intro p hp
  rw [hU.dt_sub hV hS.t_pos hS.relative_open hp, Pi.sub_apply, Pi.sub_apply,
    ← hu p hp, ← hv p hp]
  simp only [hU.dx_sub hV hp, map_sub, Finset.sum_sub_distrib]
  abel

theorem RegularOn.correction_cont (h : S.RegularOn T D) : ContinuousOn (S.correction T) D := by
  have hA : ContinuousOn (fun p => ∑ j, dx (S.A j) j p) D :=
    continuousOn_finsetSum _ fun j _ => (h.A_reg j).dx_cont j
  exact ((h.A₀_reg.dt_cont.const_smul (1 / 2 : ℝ)).add (hA.const_smul (1 / 2 : ℝ))).sub h.B_cont

end System
end Curvature.Wave
