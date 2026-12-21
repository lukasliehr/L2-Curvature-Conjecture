import Curvature.Einstein.Reduction.Action

/-!
# Euclidean reduction coefficients

`st:fd029-1:reduction-coefficients`. Each coefficient has a global
compactly supported smooth extension agreeing on a neighbourhood of
the complete outer coefficient region. No choice of extension is part
of the state or the initial data.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Reduction

section Cutoff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def Extension (K : Set V) (f : V → W) : Prop :=
  ∃ g : V → W, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝ˢ K] f ∧
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C

theorem smooth_extension [FiniteDimensional ℝ V] {K U : Set V} {f : V → W}
    (hk : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) : Extension K f := by
  obtain ⟨χ,hχ,_,h₁,hc,hs,_⟩ := compact_cutoff hk ho hu
  let g := fun x => χ x • f x
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x ∈ tsupport χ
    · exact hχ.contDiffAt.smul (hf.contDiffAt (ho.mem_nhds (hs h)))
    · apply (contDiffAt_const (c := (0:W))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with y hy
      rw [show g y = χ y • f y from rfl,image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have hK : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hc (isClosed_tsupport g) (tsupport_smul_subset_left _ _)
  refine ⟨g,hg,hK,?_,fun m => ?_⟩
  · filter_upwards [h₁] with x hx
    rw [show g x = χ x • f x from rfl,hx,one_smul]
  · obtain ⟨C,hC⟩ := (hK.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
      (hg.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
    exact ⟨C,(norm_nonneg _).trans (hC 0),hC⟩

end Cutoff

def region (L : Region) : Set E := decode ⁻¹' L.carrier

theorem region_compact (L : Region) : IsCompact (region L) := by
  have he : region L = (entryEquiv 4) '' L.carrier := by
    ext z
    constructor
    · exact fun hz => ⟨decode z,hz,(entryEquiv 4).apply_symm_apply _⟩
    · rintro ⟨w,hw,rfl⟩
      change decode (entryEquiv 4 w) ∈ L.carrier
      rwa [decode,ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  exact L.compact.image (entryEquiv 4).continuous

theorem region_subset (L : Region) : region L ⊆ domain := fun _ hz => L.subset hz

theorem extension (L : Region) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → W} (hf : ContDiffOn ℝ ∞ f domain) : Extension (region L) f :=
  smooth_extension (region_compact L) domain_open (region_subset L) hf

theorem extensions (L : Region) :
    Extension (region L) A₀ ∧ (∀ j, Extension (region L) (fun z => A z j)) ∧
    (∀ j, Extension (region L) (fun z => P z j)) ∧ Extension (region L) B :=
  ⟨extension L A₀_smooth,fun j => extension L (A_smooth j),
    fun j => extension L (P_smooth j),extension L B_smooth⟩

end Curvature.Einstein.Reduction
