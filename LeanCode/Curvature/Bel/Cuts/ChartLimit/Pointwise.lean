import Curvature.Bel.Cuts.ChartLimit.Basic

/-!
# Pointwise limits on the rescaled chart

For `st:fd021-1:chart-limit`, a selected face can meet an unselected
zero level even on a set of positive area. The difference quotient in
the first coordinate stays bounded and the ratio of scales tends to
zero. Only other selected zero levels must be discarded.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Bel.Cuts.ChartLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Profile) (S : Set ι) (i : ι)
    {U K : Set ChartPoint} {a : ChartPoint → ℝ} {g : ι → ChartPoint → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem tie {i j : ι} (hi : i ∈ S) (hj : j ∉ S) {f : ChartPoint → ℝ} (p : ChartPoint)
    (hz : f (0,p.2) = 0) (hd : DifferentiableAt ℝ f (0,p.2)) :
    Tendsto (fun m => f (stretch S i m p) / width S j m) atTop (𝓝 0) := by
  let c (r : ℝ) : ChartPoint := (r * p.1,p.2)
  have hc : DifferentiableAt ℝ c 0 :=
    (differentiableAt_id.mul_const _).prodMk (differentiableAt_const _)
  have hc₀ : c 0 = (0,p.2) := by simp [c]
  have hf : DifferentiableAt ℝ (f ∘ c) 0 :=
    (show DifferentiableAt ℝ f (c 0) by rw [hc₀]; exact hd).comp 0 hc
  have hw : Tendsto (width S i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨width_zero _ _,.of_forall fun m => width_pos _ _ m⟩
  have ht := δ_zero.mul (hf.hasDerivAt.tendsto_slope_zero_right.comp hw)
  rw [zero_mul] at ht
  refine ht.congr' (.of_forall fun m => ?_)
  simp only [Function.comp_apply,zero_add,hc₀,hz,sub_zero,smul_eq_mul,← width_ratio hi hj]
  change width S i m / width S j m * ((width S i m)⁻¹ * f (stretch S i m p)) = _
  rw [div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = (width S i m * (width S i m)⁻¹) * (f (stretch S i m p) * (width S j m)⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (width_pos _ _ _).ne',one_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem factor (hU : IsOpen U) {i j : ι} (hi : i ∈ S)
    (hg : ContinuousOn (g j) U)
    (hd : ∀ q ∈ U, g j q = 0 → DifferentiableAt ℝ (g j) q) (p : ChartPoint)
    (hp : (0,p.2) ∈ U) (hn : 0 ≤ g j (0,p.2))
    (hne : j ∈ S → g j (0,p.2) ≠ 0) :
    Tendsto (fun m => P.θ (g j (stretch S i m p) / width S j m)) atTop (𝓝 1) := by
  rcases hn.eq_or_lt with he|hl
  · have hh := tie S hi (fun hj => hne hj he.symm) p he.symm (hd _ hp he.symm)
    have h₀ : P.θ 0 = 1 := P.one (by norm_num)
    exact h₀ ▸ (P.smooth.continuous.tendsto 0).comp hh
  · have ht := (hg.continuousAt (hU.mem_nhds hp)).tendsto.comp (stretch_tendsto S i p)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (lt_mem_nhds hl)] with m hm
    exact (P.one ((by norm_num : -(1 / 2 : ℝ) ≤ 0).trans
      (div_nonneg (le_of_lt hm) (width_pos _ _ m).le))).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem main_tendsto (hU : IsOpen U) (ha : ContinuousOn a U)
    (p : ChartPoint) (hp : (0,p.2) ∈ U) :
    Tendsto (fun m => mainTerm P S i U a m p) atTop (𝓝 (deriv P.θ p.1 * a (0,p.2))) := by
  have ht := (ha.continuousAt (hU.mem_nhds hp)).tendsto.comp (stretch_tendsto S i p)
  refine (ht.const_mul _).congr' ?_
  filter_upwards [(stretch_tendsto S i p).eventually (hU.mem_nhds hp)] with m hm
  rw [mainTerm,indicator_of_mem (show p ∈ stretch S i m ⁻¹' U from hm)]
  rfl

private theorem off_Z (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hs : ∀ q ∈ U, q ∉ K → a q = 0) (hg : ∀ j, j ≠ i → ContinuousOn (g j) U)
    (p : ChartPoint) (hy : p.2 ∉ Z U g i) :
    ∀ᶠ m in atTop, upper P S i U a g m p = 0 := by
  by_cases hp : (0,p.2) ∈ U
  · have hn : ¬∀ j, j ≠ i → 0 ≤ g j (0,p.2) := fun h => hy ⟨hp,h⟩
    push Not at hn
    obtain ⟨j,hj,hneg⟩ := hn
    have ht := ((hg j hj).continuousAt (hU.mem_nhds hp)).tendsto.comp (stretch_tendsto S i p)
    have hh := ht.add (width_zero S j)
    rw [add_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds hneg)] with m hm
    have hz : P.θ (g j (stretch S i m p) / width S j m) = 0 := by
      apply P.zero
      rw [div_le_iff₀ (width_pos _ _ m),neg_one_mul]
      change g j (stretch S i m p) + width S j m < 0 at hm
      linarith
    rw [upper_of_notMem _ _ _ hy,integrand_eq,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) hz,mul_zero]
  · have hnot : (0,p.2) ∈ Kᶜ := fun h => hp (hKU h)
    filter_upwards [(stretch_tendsto S i p).eventually (hK.isClosed.isOpen_compl.mem_nhds hnot)]
      with m hm
    rw [upper_of_notMem _ _ _ hy,integrand_eq,mainTerm]
    by_cases h : p ∈ stretch S i m ⁻¹' U
    · rw [indicator_of_mem h,hs _ h hm,mul_zero,zero_mul]
    · rw [indicator_of_notMem h,zero_mul]

theorem upper_tendsto (hU : IsOpen U) (ha : ContinuousOn a U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hs : ∀ p ∈ U, p ∉ K → a p = 0)
    (hg : ∀ j, j ≠ i → ContinuousOn (g j) U)
    (hd : ∀ j, j ≠ i → ∀ p ∈ U, g j p = 0 → DifferentiableAt ℝ (g j) p)
    (hnull : i ∈ S → ∀ j ∈ S, j ≠ i → volume {y ∈ Z U g i | g j (0,y) = 0} = 0) :
    ∀ᵐ p : ChartPoint ∂volume, Tendsto (fun m => upper P S i U a g m p) atTop
      (𝓝 (deriv P.θ p.1 * (Z U g i).indicator (fun y => a (0,y)) p.2)) := by
  have hgood : ∀ᵐ y : ChartSpace ∂volume, ∀ j, i ∈ S → j ∈ S →
      j ≠ i → y ∈ Z U g i → g j (0,y) ≠ 0 := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases h : i ∈ S ∧ j ∈ S ∧ j ≠ i
    · have h₀ : ∀ᵐ y : ChartSpace ∂volume, y ∉ {y ∈ Z U g i | g j (0,y) = 0} :=
        ae_iff.mpr (by simpa using hnull h.1 j h.2.1 h.2.2)
      exact h₀.mono fun _ hy _ _ _ hz he => hy ⟨hz,he⟩
    · exact .of_forall fun _ hi hj hn => (h ⟨hi,hj,hn⟩).elim
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae hgood]
    with p hp
  by_cases hy : p.2 ∈ Z U g i
  · rw [indicator_of_mem hy]
    have hm := main_tendsto P S i hU ha p hy.1
    by_cases hi : i ∈ S
    · have ht := tendsto_finsetProd (f := fun j m => P.θ (g j (stretch S i m p) / width S j m))
        (a := fun _ => (1 : ℝ)) (Finset.univ.erase i) (fun j hj => by
          have hji := (Finset.mem_erase.mp hj).1
          exact factor P S hU hi (hg _ hji) (hd _ hji) p hy.1 (hy.2 _ hji)
            (fun h => hp j hi h hji hy))
      rw [Finset.prod_const_one] at ht
      simpa only [upper_selected _ _ _ _ _ _ hi,integrand_eq,mul_one] using hm.mul ht
    · exact hm.congr' (.of_forall fun m => (upper_of_mem P S i hi hy m).symm)
  · rw [indicator_of_notMem hy,mul_zero]
    exact EventuallyEq.tendsto (off_Z P S i hU hK hKU hs hg p hy)

end Curvature.Bel.Cuts.ChartLimit
