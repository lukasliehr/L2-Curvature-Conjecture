import Curvature.Optical.Massive.Lists.Sums

/-!
# Assembling contractive value maps into one list pivot

Separate the finite direct sum argument from any particular
realization of a component graph.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Sums
open Sharp (X)

variable {ι : Type*} [Fintype ι] {V H : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {μ : Measure X}
    (j : ∀ i, H i →L[ℝ] Lp (V i) 2 μ)
    (hj : ∀ i x, ‖j i x‖ ≤ ‖x‖)

def mapLinear : PiLp 2 H →ₗ[ℝ] Lp (PiLp 2 V) 2 μ where
  toFun u := merge fun i => j i (u i)
  map_add' u v := by
    apply Sums.ext
    intro i
    rw [map_add,part_merge,part_merge,part_merge,PiLp.add_apply,map_add]
  map_smul' c u := by
    apply Sums.ext
    intro i
    rw [RingHom.id_apply,map_smul,part_merge,part_merge,PiLp.smul_apply,map_smul]

theorem mapLinear_part (u : PiLp 2 H) (i : ι) : part i (mapLinear j u) = j i (u i) :=
  part_merge (fun k => j k (u k)) i

include hj in
theorem map_bound (u : PiLp 2 H) : ‖mapLinear j u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (mapLinear_part j u i)).trans_le
      (hj i (u i))) 2

def map (hj : ∀ i x, ‖j i x‖ ≤ ‖x‖) : PiLp 2 H →L[ℝ] Lp (PiLp 2 V) 2 μ :=
  (mapLinear j).mkContinuous 1 fun u => (map_bound j hj u).trans_eq (one_mul _).symm

theorem map_part (u : PiLp 2 H) (i : ι) : part i (map j hj u) = j i (u i) :=
  mapLinear_part j u i

theorem map_injective (hi : ∀ i, Function.Injective (j i)) : Function.Injective (map j hj) := by
  intro u v he
  apply PiLp.ext
  intro i
  apply hi
  rw [← map_part j hj u,← map_part j hj v,he]

theorem map_ae (u : PiLp 2 H) (f : X → PiLp 2 V)
    (he : ∀ i, ⇑(j i (u i)) =ᵐ[μ] fun x => f x i) :
    ⇑(map j hj u) =ᵐ[μ] f := by
  have ha (i) : ∀ᵐ x ∂μ, map j hj u x i = f x i := by
    have hh := part_ae i (map j hj u)
    rw [map_part] at hh
    exact hh.symm.trans (he i)
  exact (ae_all_iff.mpr ha).mono fun _ h => PiLp.ext h

end Curvature.Optical.Massive.Sums
