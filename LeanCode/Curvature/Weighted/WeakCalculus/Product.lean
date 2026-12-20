import Curvature.Weighted.WeakCalculus.Classical
import Curvature.Measure.Mollifier.Product

/-!
# Local weak product formula

Lemma 5.9 (`st:fm005-1:weak-calculus`), multiplication and locality.
A smooth coefficient is only defined on the open set in question.
The derivatives are the chosen restricted-measure representatives.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff Topology

noncomputable section

namespace Curvature.Weighted
open Sobolev Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω V : Region}
    {s : ℕ} {f g : X → E} {η : X → ℝ} {α β : Index} {i : Fin 3}

omit [NormedSpace ℝ E] in
theorem LocalL2.restrict (hf : LocalL2 Ω f) (hV : V ≤ Ω) : LocalL2 V f :=
  fun K hK => hf K (hK.trans hV)

theorem LocalL2.smul_continuous (hf : LocalL2 Ω f) (hη : ContinuousOn η Ω) :
    LocalL2 Ω (fun x => η x • f x) := by
  intro K hK hc
  obtain ⟨C, hC⟩ := hc.bddAbove_image (hη.norm.mono hK)
  refine (hf K hK hc).of_le_mul (c := C)
    (((hη.mono hK).aestronglyMeasurable hc.measurableSet).smul (hf K hK hc).1) ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC ⟨x, hx, rfl⟩) (norm_nonneg _)

theorem LocalSobolev.restrict (hf : LocalSobolev Ω s f) (hV : V ≤ Ω) : LocalSobolev V s f := by
  refine ⟨hf.localL2.restrict hV, fun a => ?_⟩
  obtain ⟨u, h, hd⟩ := hf.exists_deriv a
  exact ⟨u, h.restrict hV, HasWeakDeriv.restrict hd hV⟩

theorem LocalSobolev.of_le (hf : LocalSobolev Ω s f) {m : ℕ} (hm : m ≤ s) :
    LocalSobolev Ω m f :=
  ⟨hf.localL2, fun a => hf.exists_deriv ⟨a.val, mem_indices.mpr
    ((mem_indices.mp a.property).trans hm)⟩⟩

theorem LocalSobolev.partial (hf : LocalSobolev Ω s f) (hα : degree α ≤ s) :
    HasWeakPartial Ω α f (derivative Ω α f) :=
  hf.weak ⟨α, mem_indices.mpr hα⟩

theorem LocalSobolev.partial_local [CompleteSpace E] (hf : LocalSobolev Ω s f)
    (hα : degree α ≤ s) : LocalL2 Ω (derivative Ω α f) :=
  hf.derivative_local ⟨α, mem_indices.mpr hα⟩

@[simp] theorem degree_step (α : Index) (i : Fin 3) : degree (α + unitIndex i) = degree α + 1 := by
  simp [degree, Pi.add_apply, Finset.sum_add_distrib, unitIndex, Pi.single_apply]

theorem degree_mono (h : β ≤ α) : degree β ≤ degree α :=
  Finset.sum_le_sum fun i _ => h i

theorem coordinateDirections_step (α : Index) (i : Fin 3) :
    (coordinateDirections (α + unitIndex i)).Perm (coordinateDirections α ++ [axis i]) := by
  have h := (word_add_perm α i).map axis
  simp only [word, axis, List.map_flatMap, List.map_replicate, List.map_cons] at h
  have he : ([axis i] ++ coordinateDirections α).Perm (coordinateDirections α ++ [axis i]) :=
    List.perm_append_comm
  exact h.trans he

theorem LocalSobolev.derivative_step (hf : LocalSobolev Ω s f) (hα : degree α + 1 ≤ s)
    (i : Fin 3) : HasWeakDeriv volume Ω [axis i] (derivative Ω α f)
      (derivative Ω (α + unitIndex i) f) := by
  have h := hf.partial (α := α + unitIndex i) (by rwa [degree_step])
  exact HasWeakDeriv.of_append (hf.partial ((Nat.le_succ _).trans hα))
    (HasWeakDeriv.perm h (coordinateDirections_step α i))

theorem LocalSobolev.derivative_restrict [CompleteSpace E] (hf : LocalSobolev Ω s f)
    (hV : V ≤ Ω) (hα : degree α ≤ s) :
    derivative V α f =ᵐ[vol V] derivative Ω α f :=
  derivative_unique (HasWeakDeriv.restrict (hf.partial hα) hV)

theorem LocalSobolev.vanish [CompleteSpace E] (hf : LocalSobolev Ω s f)
    (hV : V ≤ Ω) (hz : f =ᵐ[vol V] 0) (hα : degree α ≤ s) :
    derivative Ω α f =ᵐ[vol V] 0 :=
  (HasWeakDeriv.restrict (hf.partial hα) hV).zero_of_source hz

/-- Each weak derivative index appears exactly once, with the
multi-index coefficient from the repeated product rule. -/
def productPartial (Ω : Region) (η : X → ℝ) (f : X → E) (α : Index) (x : X) : E :=
  ∑ β ∈ subindices α, binomial α β • (derivs axis (α - β) η x • derivative Ω β f x)

@[simp] theorem productPartial_zero (Ω : Region) (η : X → ℝ) (f : X → E) :
    productPartial Ω η f 0 = fun x => η x • f x := by
  funext x
  simp [productPartial, show (0 : Index) - 0 = 0 from funext fun _ => rfl]

variable [CompleteSpace E]

theorem productPartial_local (hf : LocalSobolev Ω s f) (hη : ContDiffOn ℝ ∞ η Ω)
    (hα : degree α ≤ s) : LocalL2 Ω (productPartial Ω η f α) := by
  intro K hK hc
  unfold productPartial
  refine memLp_finsetSum _ fun β hβ => ?_
  have h := (hf.partial_local ((degree_mono (mem_subindices.mp hβ)).trans hα)).smul_continuous
    (smooth_derivs axis hη Ω.isOpen (α - β)).continuousOn
  simpa only [Nat.cast_smul_eq_nsmul] using!
    (h K hK hc).const_smul (binomial α β : ℝ)

omit [CompleteSpace E] in
theorem productPartial_step (hf : LocalSobolev Ω s f) (hη : ContDiffOn ℝ ∞ η Ω)
    (hα : degree α + 1 ≤ s) (i : Fin 3) :
    HasWeakDeriv volume Ω [axis i] (productPartial Ω η f α)
      (productPartial Ω η f (α + unitIndex i)) := by
  let H (β γ : Index) (x : X) := derivs axis γ η x • derivative Ω β f x
  have step (β : Index) (hβ : β ∈ subindices α) :
      HasWeakDeriv volume Ω [axis i] (fun x => binomial α β • H β (α - β) x)
        (fun x => binomial α β •
          (H β (α - β + unitIndex i) x + H (β + unitIndex i) (α - β) x)) := by
    have hh := hf.derivative_step (α := β)
      ((Nat.add_le_add_right (degree_mono (mem_subindices.mp hβ)) 1).trans hα) i
    have h := (hh.mul_cutoff (smooth_derivs axis hη Ω.isOpen (α - β))).smul (binomial α β : ℝ)
    simp only [Nat.cast_smul_eq_nsmul] at h
    refine h.congr EventuallyEq.rfl ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    dsimp only [H]
    rw [derivs_step axis hη Ω.isOpen _ _ hx, add_comm]
  refine (HasWeakDeriv.finset_sum _ (u := fun β x => binomial α β • H β (α - β) x)
    (w := fun β x => binomial α β •
      (H β (α - β + unitIndex i) x + H (β + unitIndex i) (α - β) x)) step).congr
      EventuallyEq.rfl (.of_forall fun x => ?_)
  exact (sum_binomial_step α i (fun β γ => H β γ x)).symm

omit [CompleteSpace E] in
theorem productPartial_weak (hf : LocalSobolev Ω s f) (hη : ContDiffOn ℝ ∞ η Ω)
    (hα : degree α ≤ s) :
    HasWeakPartial Ω α (fun x => η x • f x) (productPartial Ω η f α) := by
  induction α using index_induction with
  | base =>
    rw [productPartial_zero, HasWeakPartial, coordinateDirections_zero]
    exact HasWeakDeriv.refl (hf.localL2.smul_continuous hη.continuousOn).locallyIntegrable
  | step α i ih =>
    rw [degree_step] at hα
    exact (HasWeakDeriv.append (ih ((Nat.le_succ _).trans hα))
      (productPartial_step hf hη hα i)).perm (coordinateDirections_step α i).symm

theorem LocalSobolev.mul_smooth (hf : LocalSobolev Ω s f) (hη : ContDiffOn ℝ ∞ η Ω) :
    LocalSobolev Ω s (fun x => η x • f x) := by
  refine ⟨hf.localL2.smul_continuous hη.continuousOn, fun a => ?_⟩
  have h := mem_indices.mp a.property
  exact ⟨_, productPartial_local hf hη h, productPartial_weak hf hη h⟩

theorem LocalSobolev.product_formula (hf : LocalSobolev Ω s f) (hη : ContDiffOn ℝ ∞ η Ω)
    (hα : degree α ≤ s) :
    derivative Ω α (fun x => η x • f x) =ᵐ[vol Ω] productPartial Ω η f α :=
  derivative_unique (productPartial_weak hf hη hα)

end Curvature.Weighted
