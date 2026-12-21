import Curvature.Hilbert.Sections

/-!
# Measurable components in arbitrary smooth local frames

For `st:green:conventions` (1), the component map on the total space
is continuous over the frame domain. In a bundle trivialization the
matrix with columns given by the frame is invertible there, with
continuous inverse. No orthonormality of the local frame is needed.
-/

open Filter MeasureTheory Set Bundle FiberBundle Module TopologicalSpace
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace ENNReal
noncomputable section

namespace Curvature.Green

open Hilbert.Sections

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {ι : Type*} {k : ℕ∞ω}
    {v : ι → ∀ x, V x} {O : Set M} {s : ∀ x, V x}

section Change

variable [Fintype ι] (e : Trivialization F (π F V)) [MemTrivializationAtlas e]

private def columns (v : ι → ∀ x, V x) (p : M) : (ι → ℝ) →L[ℝ] F :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ (ι → ℝ) F (ContinuousLinearMap.proj i)
    (e (TotalSpace.mk' F p (v i p))).2

omit [FiniteDimensional ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [MemTrivializationAtlas e] in
private theorem columns_apply (p : M) (z : ι → ℝ) :
    columns e v p z = ∑ i, z i • (e (TotalSpace.mk' F p (v i p))).2 := by
  rw [columns,sum_apply]
  rfl

omit [FiniteDimensional ℝ F] in
private theorem columns_equiv (h : IsLocalFrameOn I F k v O) {p : M}
    (hp : p ∈ O) (he : p ∈ e.baseSet) :
    (((h.toBasisAt hp).equivFun.symm.trans (e.linearEquivAt ℝ p he)).toContinuousLinearEquiv
        |>.toContinuousLinearMap) = columns e v p := by
  apply ContinuousLinearMap.ext
  intro z
  change e.linearEquivAt ℝ p he ((h.toBasisAt hp).equivFun.symm z) = _
  rw [Basis.equivFun_symm_apply,map_sum,columns_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,h.toBasisAt_coe]
  rfl

omit [FiniteDimensional ℝ F] in
private theorem columns_coeff (h : IsLocalFrameOn I F k v O) {z : TotalSpace F V}
    (hz : z.1 ∈ O) (he : z.1 ∈ e.baseSet) (i : ι) :
    (columns e v z.1).inverse (e z).2 i = h.coeff i z.1 z.2 := by
  have hi : (columns e v z.1).IsInvertible := ⟨_,columns_equiv e h hz he⟩
  have hh : (columns e v z.1).inverse (e z).2 = (h.toBasisAt hz).equivFun z.2 := by
    apply hi.injective
    rw [hi.self_apply_inverse,← columns_equiv e h hz he]
    change (e z).2 = e.linearEquivAt ℝ z.1 he
      ((h.toBasisAt hz).equivFun.symm ((h.toBasisAt hz).equivFun z.2))
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [hh]
  simp only [IsLocalFrameOn.coeff,dif_pos hz]
  rfl

omit [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [MemTrivializationAtlas e] in
private theorem columns_continuous (h : IsLocalFrameOn I F k v O) :
    ContinuousOn (columns e v) (O ∩ e.baseSet) := by
  unfold columns
  refine continuousOn_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) F
      (ContinuousLinearMap.proj i)).continuous.comp_continuousOn ?_
  exact e.continuousOn.snd.comp ((h.contMDiffOn i).continuousOn.mono inter_subset_left)
    (fun _ hx => e.mem_source.mpr hx.2)

end Change

theorem frame_coeff_continuous (h : IsLocalFrameOn I F k v O) (ho : IsOpen O) (i : ι) :
    ContinuousOn (fun z : TotalSpace F V => h.coeff i z.1 z.2) ((π F V) ⁻¹' O) := by
  intro z hz
  letI := h.fintypeOfFiniteDimensional (show z.1 ∈ O from hz)
  let e := trivializationAt F V z.1
  have he : z.1 ∈ e.baseSet := mem_baseSet_trivializationAt F V _
  have hu : z.1 ∈ O ∩ e.baseSet := ⟨hz,he⟩
  have hh := (ho.inter e.open_baseSet).mem_nhds hu
  have hc := (columns_continuous e h).continuousAt hh
  have hi : (columns e v z.1).IsInvertible := ⟨_,columns_equiv e h hz he⟩
  have hm := (hi.contDiffAt_map_inverse (n := ∞)).continuousAt.comp hc
  have hd := hm.comp (continuous_proj F V).continuousAt
  have ha := e.continuousOn.snd.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr he))
  apply ContinuousAt.continuousWithinAt
  apply ((continuous_apply i).continuousAt.comp (hd.clm_apply ha)).congr
  filter_upwards [(continuous_proj F V).continuousAt.preimage_mem_nhds hh] with w hw
  exact columns_coeff e h hw.1 hw.2 i

theorem frame_coeff_measurable [MeasurableSpace M] (h : IsLocalFrameOn I F k v O)
    (ho : IsOpen O) (hs : MeasurableSection F s) (i : ι) :
    Measurable (fun x => h.coeff i x (s x)) := by
  letI : MeasurableSpace (TotalSpace F V) := borel _
  letI : BorelSpace (TotalSpace F V) := ⟨rfl⟩
  let f := fun z : TotalSpace F V => h.coeff i z.1 z.2
  have hm : Measurable f := by
    refine measurable_of_restrict_of_restrict_compl
      ((ho.preimage (continuous_proj F V)).measurableSet)
      (frame_coeff_continuous h ho i).restrict.measurable ?_
    have he : ((π F V) ⁻¹' O)ᶜ.restrict f = fun _ => 0 := by
      funext z
      exact LinearMap.congr_fun (h.coeff_apply_of_notMem z.property i) z.val.2
    rw [he]
    exact measurable_const
  exact hm.comp hs

end Curvature.Green
