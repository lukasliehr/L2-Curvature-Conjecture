import Curvature.Elliptic.Conventions
import Curvature.Connection.Buffer.Sobolev
import Curvature.Weighted.Conventions
import Curvature.Weighted.Products.Basic

/-!
# Coordinate sums on the reference chart

For `st:fd038-2:conventions` count every multi-index once. Use
the base 1 + ‖x‖ and sum the individual L² norms, including the
zeroth one. The local assumption in the definition is the existence
of locally integrable weak representatives. Local L² follows from
the finite sum, also in the weighted case.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

open Weighted (JetIndex StringIndex degree derivative ordered LocalL2 LocalSobolev)
open Sobolev (HasWeakPartial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m j : ℕ} {δ : ℝ} {f : Field E}

/-- Locally integrable weak derivatives through order m, including order zero. -/
def Partials (m : ℕ) (f : Field E) : Prop :=
  ∀ α : JetIndex m, ∃ d : Field E, HasWeakPartial ⊤ α.val f d

def weighted (m : ℕ) (δ : ℝ) (f : Field E) := Extension.Classical.sumNorm ⊤ m δ f

def unweighted (m : ℕ) (f : Field E) :=
  ∑ α : JetIndex m, eLpNorm (derivative ⊤ α.val f) 2 volume

def MemWeighted (m : ℕ) (δ : ℝ) (f : Field E) := Partials m f ∧ weighted m δ f < ⊤

def Mem (m : ℕ) (f : Field E) := Partials m f ∧ unweighted m f < ⊤

def D (j : ℕ) (f : Field E) := ordered ⊤ j f

theorem weighted_eq (m : ℕ) (δ : ℝ) (f : Field E) :
    weighted m δ f = ∑ α : JetIndex m, eLpNorm
      (fun x => (1 + ‖x‖) ^ ((degree α.val : ℝ) - δ - 3/2) • derivative ⊤ α.val f x) 2 volume := by
  rw [weighted,Extension.Classical.sumNorm]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Extension.Classical.termNorm,Weighted.vol_top]
    rfl

theorem Partials.weak (hf : Partials m f) (α : JetIndex m) :
    HasWeakPartial ⊤ α.val f (derivative ⊤ α.val f) :=
  Weighted.derivative_spec (hf α).choose_spec

theorem Partials.ordered (hf : Partials m f) (hj : j ≤ m) (σ : StringIndex j) :
    Sobolev.HasWeakDeriv volume ⊤ (Weighted.directions σ) f (fun x => D j f x σ) := by
  let α : JetIndex m := ⟨Weighted.multiplicity σ,
    Weighted.mem_indices.mpr ((Weighted.degree_multiplicity σ).trans_le hj)⟩
  exact (hf.weak α).perm (Weighted.directions_perm σ).symm

theorem Mem.partial_mem (hf : Mem m f) (α : JetIndex m) :
    MemLp (derivative ⊤ α.val f) 2 volume := by
  have hm := (hf.1.weak α).target.aestronglyMeasurable
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hm
  exact ⟨hm,ENNReal.sum_lt_top.mp hf.2 α (Finset.mem_univ _)⟩

private theorem local_of_partials (hf : Partials m f)
    (hl : ∀ α : JetIndex m, LocalL2 ⊤ (derivative ⊤ α.val f)) :
    LocalSobolev ⊤ m f :=
  ⟨by simpa using hl (Weighted.zeroIndex m),fun α => ⟨_,hl α,hf.weak α⟩⟩

theorem Mem.localSobolev (hf : Mem m f) : LocalSobolev ⊤ m f :=
  local_of_partials hf.1 fun α K _ _ => (hf.partial_mem α).restrict K

theorem MemWeighted.localSobolev (hf : MemWeighted m δ f) : LocalSobolev ⊤ m f := by
  refine local_of_partials hf.1 fun α => ?_
  let a := Extension.Classical.multiplier δ α.val
  have hc : Continuous a := Extension.Classical.continuous_multiplier _ _
  have hp (x) : 0 < a x := Extension.Classical.multiplier_pos _ _ x
  have hm : MemLp (fun x => a x • derivative ⊤ α.val f x) 2 (Weighted.vol ⊤) :=
    ⟨hc.aestronglyMeasurable.smul (hf.1.weak α).target.aestronglyMeasurable,
      ENNReal.sum_lt_top.mp hf.2 α (Finset.mem_univ _)⟩
  have hl : LocalL2 ⊤ (fun x => a x • derivative ⊤ α.val f x) :=
    fun K hK _ => hm.mono_measure (Measure.restrict_mono_set _ hK)
  have he := hl.smul_continuous (hc.inv₀ (fun x => (hp x).ne')).continuousOn
  simpa only [Pi.inv_apply,inv_smul_smul₀ (hp _).ne'] using he

theorem mem_iff : Mem m f ↔ Weighted.MemSobolev ⊤ m f := by
  have h : unweighted m f < ⊤ ↔ Weighted.unweightedNorm ⊤ m f < ⊤ := by
    rw [unweighted,ENNReal.sum_lt_top,Weighted.unweightedNorm_finite_iff,Weighted.vol_top]
    simp
  exact ⟨fun hf => ⟨hf.localSobolev,h.mp hf.2⟩,
    fun hf => ⟨fun α => ⟨_,hf.1.weak α⟩,h.mpr hf.2⟩⟩

theorem memWeighted_iff : MemWeighted m δ f ↔ Weighted.MemWeighted ⊤ m δ f := by
  have h : weighted m δ f < ⊤ ↔ Extension.Classical.multiNorm ⊤ m δ f < ⊤ := by
    rw [weighted,Extension.Classical.sumNorm,ENNReal.sum_lt_top,
      Extension.Classical.multiNorm_finite_iff]
    simp
  rw [← Extension.Classical.mem_iff]
  exact ⟨fun hf => ⟨hf.localSobolev,h.mp hf.2⟩,
    fun hf => ⟨fun α => ⟨_,hf.1.weak α⟩,h.mpr hf.2⟩⟩

end Curvature.Elliptic.ReferenceChart
