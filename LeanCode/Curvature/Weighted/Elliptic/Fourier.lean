import Curvature.Weighted.Elliptic.Norms
import Curvature.Sobolev.WeightedEmbedding
import Curvature.Weighted.Products.Basic

/-!
# The Fourier norm of the real core classes

The exact integer formula identifies the extended expression used in
`st:weighted-elliptic-b:AE-class` with the norm in the real Hilbert space.
Each weak derivative, as a map to physical L² classes, is continuous.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Weighted.Elliptic

variable {E : Type*} [NormedAddCommGroup E] {s : ℕ}

section Core
variable [NormedSpace ℝ E] {v w : X → E}

theorem core_unweighted (s : ℕ) (v : X → E) : unweightedSq ⊤ s v ≤ coreSq s v := by
  rw [unweightedSq,coreSq,vol_top]
  refine Finset.sum_le_sum fun α _ => le_mul_of_one_le_left zero_le ?_
  exact_mod_cast Sobolev.coefficient_pos s α.val

theorem core_ae [CompleteSpace E] (hv : LocalSobolev ⊤ s v) (he : v =ᵐ[volume] w) :
    coreSq s v = coreSq s w := by
  refine Finset.sum_congr rfl fun α _ => ?_
  have hd := hv.derivative_congr (vol_top.symm ▸ he) α
  rw [vol_top] at hd
  rw [eLpNorm_congr_ae hd]

theorem core_mem (hv : LocalSobolev ⊤ s v) (hn : coreSq s v < ⊤) : MemSobolev ⊤ s v := by
  refine ⟨hv,?_⟩
  rw [unweightedNorm,ENNReal.rpow_lt_top_iff_of_pos (by positivity)]
  exact lt_of_le_of_lt (core_unweighted _ _) hn

end Core

section Fourier
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v : X → E}

abbrev Core (s : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := Sobolev.Hs.realSpace (s:ℝ) 3 E

namespace Core
open Sobolev

def value (u : Core s E) : L2Class 3 E := Hs.realPhysical (Nat.cast_nonneg s) u

theorem derivatives (u : Core s E) : HasL2Partials s (value u) :=
  (Hs.mem_real_integer_iff s _).mp ⟨u,rfl⟩

def jet (u : Core s E) (α : JetIndex s) : L2Class 3 E :=
  (derivatives u α.val α.property).choose

theorem weak (u : Core s E) (α : JetIndex s) :
    HasWeakPartial ⊤ α.val (value u) (jet u α) :=
  (derivatives u α.val α.property).choose_spec

theorem localSobolev (u : Core s E) : LocalSobolev ⊤ s (value u) :=
  ⟨fun _ _ _ => (Lp.memLp _).restrict _,fun α =>
    ⟨_,fun _ _ _ => (Lp.memLp _).restrict _,weak u α⟩⟩

theorem derivative_ae (u : Core s E) (α : JetIndex s) :
    derivative ⊤ α.val (value u) =ᵐ[volume] jet u α := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  simpa only [vol_top] using derivative_unique (weak u α)

theorem norm_sq_jet (u : Core s E) :
    ‖u‖ ^ 2 = ∑ α : JetIndex s, (coefficient s α.val : ℝ) * ‖jet u α‖ ^ 2 := by
  classical
  let G := fun α : MultiIndex 3 =>
    if h : α ∈ indices 3 s then jet u ⟨α,h⟩ else 0
  have hw (α : MultiIndex 3) (ha : α ∈ indices 3 s) :
      HasWeakPartial ⊤ α (value u) (G α) := by
    rw [show G α = jet u ⟨α,ha⟩ from dif_pos ha]
    exact weak u ⟨α,ha⟩
  have h := Hs.real_integer_norm_sq (u := u) hw
  rw [← Finset.sum_coe_sort (indices 3 s)] at h
  refine h.trans (Finset.sum_congr rfl fun α _ => ?_)
  rw [show G α.val = jet u α from dif_pos α.property]

theorem norm_sq (u : Core s E) :
    ENNReal.ofReal (‖u‖ ^ 2) = coreSq s (value u) := by
  rw [norm_sq_jet,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),coreSq]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eLpNorm_congr_ae (derivative_ae u α),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,Lp.enorm_def]

theorem jet_bound (u : Core s E) (α : JetIndex s) : ‖jet u α‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_jet]
  refine le_trans (b := (coefficient s α.val : ℝ) * ‖jet u α‖ ^ 2)
    (le_mul_of_one_le_left (sq_nonneg _) ?_) ?_
  · exact_mod_cast coefficient_pos s α.val
  · exact Finset.single_le_sum (f := fun i : JetIndex s => (coefficient s i.val : ℝ) * ‖jet u i‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ α)

theorem jet_add (u w : Core s E) (α : JetIndex s) :
    jet (u+w) α = jet u α + jet w α := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := HasWeakDeriv.add (weak u α) (weak w α)
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
  have he : ⇑(value (u+w)) =ᵐ[vol ⊤] ⇑(value u) + ⇑(value w) := by
    rw [value,map_add,vol_top]
    exact Lp.coeFn_add _ _
  have hh := HasWeakDeriv.eq_of_source (weak (u+w) α) h he
  rw [Opens.coe_top,Measure.restrict_univ] at hh
  exact hh

theorem continuous_jet (α : JetIndex s) :
    Continuous (fun u : Core s E => jet u α) := by
  refine (show LipschitzWith 1 (fun u : Core s E => jet u α) from
    LipschitzWith.of_dist_le_mul fun u w => ?_).continuous
  have h : jet u α - jet w α = jet (u-w) α := by
    rw [sub_eq_iff_eq_add,← jet_add,sub_add_cancel]
  rw [dist_eq_norm,dist_eq_norm,h,NNReal.coe_one,one_mul]
  exact jet_bound _ _

theorem exists_iff :
    (LocalSobolev ⊤ s v ∧ coreSq s v < ⊤) ↔
      ∃ u : Core s E, ⇑(value u) =ᵐ[volume] v := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  constructor
  · rintro ⟨h,hf⟩
    obtain ⟨u,hu,_⟩ := (core_mem h hf).exists_realSpace
    exact ⟨u,hu⟩
  rintro ⟨u,hu⟩
  refine ⟨(localSobolev u).congr (by rwa [vol_top]),?_⟩
  rw [← core_ae (localSobolev u) hu,← norm_sq]
  exact ENNReal.ofReal_lt_top

end Core
end Fourier

end Curvature.Weighted.Elliptic
