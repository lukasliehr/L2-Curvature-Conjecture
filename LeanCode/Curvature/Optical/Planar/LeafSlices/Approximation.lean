import Curvature.Heat.WeakGradient.Cutoff
import Curvature.Measure.Mollifier.H1
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Compact approximation with a smooth zero-order term

For `st:fm095-1:leaf-slices` a list `f` on the plane has the weak
derivatives `w i - B i f` with square-integrable `f`, `w i` and continuous
matrices `B i` of arbitrary growth. Smooth compact lists converge to `f`
while `∂ i + B i` of them converges to `w i`. First cut off, then mollify at
a scale adapted to the size of the matrices on the fixed compact support.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar.LeafSlices

open Heat.Plane.Exhaustion (χ radius)
open Sobolev (axis Gradient HasWeakDeriv HasWeakGradient)

local notation "X" => Sobolev.Domain 2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem tail_tendsto {E : Type*} [NormedAddCommGroup E] {v : ℕ → X → E} {g : X → ℝ}
    (hg : MemLp g 2 volume) (h : ∀ n x, ‖v n x‖ ≤ g x ∧ (‖x‖ < radius n → v n x = 0)) :
    Tendsto (fun n => eLpNorm (v n) 2 volume) atTop (𝓝 0) := by
  let A (n) := {x : X | radius n ≤ ‖x‖}
  have hm (n) : MeasurableSet (A n) := measurableSet_le measurable_const measurable_norm
  have hr : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : ∀ᵐ x ∂(volume : Measure X), ∀ᶠ n in atTop, x ∉ A n :=
    .of_forall fun x => (hr.eventually (eventually_gt_atTop ‖x‖)).mono fun _ hn => hn.not_ge
  have hu := (DominatedNorm.tails (by norm_num) (by norm_num) hg hm ht).2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) ?_
  intro n
  refine eLpNorm_mono_real fun x => ?_
  by_cases ha : x ∈ A n
  · rw [indicator_of_mem ha]
    exact (h n x).1
  · rw [indicator_of_notMem ha,(h n x).2 (lt_of_not_ge ha),norm_zero]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem two_terms {a b : X → V} {F : X → V} {c : ℝ} (hc : 0 ≤ c)
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (h : ∀ x, ‖F x‖ ≤ ‖a x‖ + c * ‖b x‖) :
    eLpNorm F 2 volume ≤ eLpNorm a 2 volume + ENNReal.ofReal c * eLpNorm b 2 volume := by
  refine (eLpNorm_mono_real h).trans ((eLpNorm_add_le ha.norm (hb.norm.const_mul c)
    (by norm_num)).trans ?_)
  rw [eLpNorm_norm]
  refine add_le_add le_rfl ?_
  have he := eLpNorm_const_smul c (fun x => ‖b x‖) 2 (volume : Measure X)
  rw [eLpNorm_norm,Real.enorm_of_nonneg hc] at he
  exact he.le

/-- One compactly supported pair is approximated together with its
zero-order term. -/
theorem local_step {f : X → V} {G : Fin 2 → X → V} {B : Fin 2 → X → V →L[ℝ] V}
    (hB : ∀ i, Continuous (B i)) (n : ℕ) (hf : MemLp f 2 volume)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hs : ∀ x, 2 * radius n < ‖x‖ → f x = 0 ∧ ∀ i, G i x = 0)
    (h : ∀ i, HasWeakDeriv volume ⊤ [axis i] f (G i)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : X → V, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ eLpNorm (g - f) 2 volume ≤ ε ∧
      ∀ i, eLpNorm (fun x => fderiv ℝ g x (axis i) + B i x (g x) -
        (G i x + B i x (f x))) 2 volume ≤ ε := by
  let m := 2 * n + 2
  have hm : 2 * radius n < radius m := by
    simp only [radius,m]
    push_cast
    linarith
  obtain ⟨M,hM,hd⟩ := Heat.Plane.Exhaustion.derivative_bound
  have hk := Heat.Plane.Exhaustion.compact m
  choose b hb using fun i => hk.exists_bound_of_continuousOn (hB i).continuousOn
  have hb₀ (i) : 0 ≤ |b i| := abs_nonneg _
  let c := 1 + M + |b 0| + |b 1|
  have hc : 1 ≤ c := by
    have := hb₀ 0
    have := hb₀ 1
    simp only [c]
    linarith
  have hbc (i : Fin 2) : 1 + (M + |b i|) ≤ c := by
    have := hb₀ 0
    have := hb₀ 1
    fin_cases i <;> simp only [c] <;> simp <;> linarith
  let δ := min ε 1 / ENNReal.ofReal c
  have hδ : 0 < δ := ENNReal.div_pos (lt_min hε one_pos).ne' ENNReal.ofReal_ne_top
  have hδε : ENNReal.ofReal c * δ ≤ ε := by
    rw [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
    exact min_le_left _ _
  have hδ₁ : δ ≤ ε := by
    refine le_trans ?_ hδε
    exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal hc)
  let G' : X → Gradient 2 V := fun x => WithLp.toLp 2 fun i => G i x
  have hG' : MemLp G' 2 volume := memLp_piLp_iff.mpr hG
  have hw : HasWeakGradient ⊤ f G' := ⟨(h 0).source,h⟩
  have hkf : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (2 * radius n)) (Function.support_subset_iff'.mpr fun x hx =>
      (hs x (by simpa using hx)).1)
  obtain ⟨g,hkg,hg,he,he'⟩ := Sobolev.exists_compact_H1_approximation hw hf hG' hkf hδ
  have hc₁ (x : X) : ‖χ m x‖ ≤ 1 := Heat.Plane.Exhaustion.bound m x
  have hone (x : X) (hx : ‖x‖ < radius m) := Heat.Plane.Exhaustion.plateau hx
  have hfix (x : X) : χ m x • f x = f x := by
    by_cases hx : ‖x‖ < radius m
    · rw [(hone x hx).1,one_smul]
    · rw [(hs x (hm.trans_le (not_lt.mp hx))).1,smul_zero]
  have hfix' (i) (x : X) : χ m x • G i x = G i x := by
    by_cases hx : ‖x‖ < radius m
    · rw [(hone x hx).1,one_smul]
    · rw [(hs x (hm.trans_le (not_lt.mp hx))).2,smul_zero]
  have hflat (i) (x : X) : fderiv ℝ (χ m) x (axis i) • f x = 0 := by
    by_cases hx : ‖x‖ < radius m
    · rw [(hone x hx).2,zero_apply,zero_smul]
    · rw [(hs x (hm.trans_le (not_lt.mp hx))).1,smul_zero]
  have hχ := Heat.Plane.Exhaustion.smooth m
  have hdiff : AEStronglyMeasurable (g - f) volume := hg.continuous.aestronglyMeasurable.sub hf.1
  refine ⟨fun x => χ m x • g x,hχ.smul hg,hk.smul_right,?_,fun i => ?_⟩
  · refine (eLpNorm_mono fun x => ?_).trans (he.le.trans hδ₁)
    rw [Pi.sub_apply,Pi.sub_apply,← hfix x,← smul_sub,hfix x,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc₁ x)
  let a : X → V := fun x => fderiv ℝ g x (axis i) - G i x
  have hma : AEStronglyMeasurable a volume :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub (hG i).1
  have hea : eLpNorm a 2 volume ≤ δ := by
    refine le_trans ?_ he'.le
    refine eLpNorm_mono fun x => ?_
    exact PiLp.norm_apply_le (p := 2) (((fun x => WithLp.toLp 2 fun j =>
      fderiv ℝ g x (axis j)) - G') x) i
  have hbound (x : X) : ‖fderiv ℝ (fun y => χ m y • g y) x (axis i) + B i x (χ m x • g x) -
      (G i x + B i x (f x))‖ ≤ ‖a x‖ + (M + |b i|) * ‖(g - f) x‖ := by
    have hD : fderiv ℝ (fun y => χ m y • g y) x (axis i) =
        χ m x • fderiv ℝ g x (axis i) + fderiv ℝ (χ m) x (axis i) • g x := by
      rw [fderiv_fun_smul (hχ.differentiable (by simp) x) (hg.differentiable (by simp) x)]
      rfl
    have hsum : fderiv ℝ (fun y => χ m y • g y) x (axis i) + B i x (χ m x • g x) -
        (G i x + B i x (f x)) = χ m x • a x + (fderiv ℝ (χ m) x (axis i) • (g x - f x) +
          χ m x • B i x (g x - f x)) := by
      have h₁ := hflat i x
      have h₂ := congrArg (B i x) (hfix x)
      rw [map_smul] at h₂
      rw [hD,map_smul,← h₂,map_sub,smul_sub,smul_sub (fderiv ℝ (χ m) x (axis i)),h₁]
      nth_rewrite 1 [← hfix' i x]
      simp only [smul_sub]
      abel
    rw [hsum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc₁ x)
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hd m x i) (norm_nonneg _)
    · by_cases hx : x ∈ tsupport (χ m)
      · rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hc₁ x)).trans ?_
        refine ((B i x).le_opNorm _).trans ?_
        exact mul_le_mul_of_nonneg_right ((hb i x hx).trans (le_abs_self _)) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,norm_zero]
        positivity
  refine (two_terms (by positivity) hma hdiff hbound).trans ?_
  refine le_trans ?_ hδε
  have hp : (0:ℝ) ≤ M + |b i| := by positivity
  calc eLpNorm a 2 volume + ENNReal.ofReal (M + |b i|) * eLpNorm (g - f) 2 volume
      ≤ δ + ENNReal.ofReal (M + |b i|) * δ := add_le_add hea (mul_le_mul_right he.le _)
    _ = ENNReal.ofReal (1 + (M + |b i|)) * δ := by
      rw [ENNReal.ofReal_add zero_le_one hp,ENNReal.ofReal_one,add_mul,one_mul]
    _ ≤ ENNReal.ofReal c * δ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbc i)) _

/-- The approximation for a list whose cut-offs have the weak derivatives
prescribed by the product rule. -/
theorem approximation {f : X → V} {w : Fin 2 → X → V} {B : Fin 2 → X → V →L[ℝ] V}
    (hB : ∀ i, Continuous (B i)) (hf : MemLp f 2 volume) (hw : ∀ i, MemLp (w i) 2 volume)
    (h : ∀ n i, HasWeakDeriv volume ⊤ [axis i] (fun x => χ n x • f x)
      (fun x => χ n x • (w i x - B i x (f x)) + fderiv ℝ (χ n) x (axis i) • f x)) :
    ∃ g : ℕ → X → V, (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      Tendsto (fun n => eLpNorm (g n - f) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (g n) x (axis i) + B i x (g n x) -
        w i x) 2 volume) atTop (𝓝 0) := by
  obtain ⟨M,hM,hd⟩ := Heat.Plane.Exhaustion.derivative_bound
  have hχ (n) := Heat.Plane.Exhaustion.smooth n
  have hk (n) := Heat.Plane.Exhaustion.compact n
  have hc₁ (n) (x : X) : ‖χ n x‖ ≤ 1 := Heat.Plane.Exhaustion.bound n x
  have hdc (n) (i : Fin 2) : Continuous fun x => fderiv ℝ (χ n) x (axis i) :=
    ((hχ n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hz (n) (x : X) (hx : 2 * radius n < ‖x‖) :
      χ n x = 0 ∧ fderiv ℝ (χ n) x = 0 := by
    have he : χ n =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      refine Sobolev.cutoff_zero ?_
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Heat.Plane.Exhaustion.pos n).le),
        le_inv_mul_iff₀ (Heat.Plane.Exhaustion.pos n),mul_comm]
      exact le_of_lt hy
    exact ⟨he.eq_of_nhds,he.fderiv_eq.trans (fderiv_const_apply _)⟩
  have hcut {u : X → V} (hu : MemLp u 2 volume) (n) : MemLp (fun x => χ n x • u x) 2 volume :=
    MemLp.of_le hu ((hχ n).continuous.aestronglyMeasurable.smul hu.1) (.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc₁ n x))
  have hcut' {u : X → V} (hu : MemLp u 2 volume) (n) (i : Fin 2) :
      MemLp (fun x => fderiv ℝ (χ n) x (axis i) • u x) 2 volume :=
    MemLp.of_le_mul (c := M) hu ((hdc n i).aestronglyMeasurable.smul hu.1) (.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hd n x i) (norm_nonneg _))
  have hBf (n) (i : Fin 2) : MemLp (fun x => χ n x • B i x (f x)) 2 volume := by
    obtain ⟨b,hb⟩ := (hk n).exists_bound_of_continuousOn (hB i).continuousOn
    have hm : AEStronglyMeasurable (fun x => χ n x • B i x (f x)) volume :=
      (hχ n).continuous.aestronglyMeasurable.smul
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          ((hB i).aestronglyMeasurable.prodMk hf.1))
    refine MemLp.of_le_mul (c := |b|) hf hm (.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport (χ n)
    · rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hc₁ n x)).trans
        (((B i x).le_opNorm _).trans ?_)
      exact mul_le_mul_of_nonneg_right ((hb x hx).trans (le_abs_self _)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,norm_zero]
      positivity
  let ε (n : ℕ) : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hε (n) : 0 < ε n := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hε₀ : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hG (n) (i : Fin 2) : MemLp (fun x => χ n x • (w i x - B i x (f x)) +
      fderiv ℝ (χ n) x (axis i) • f x) 2 volume := by
    refine MemLp.add ?_ (hcut' hf n i)
    refine ((hcut (hw i) n).sub (hBf n i)).ae_eq (.of_forall fun x => ?_)
    exact (smul_sub _ _ _).symm
  choose g hg hkg he he' using fun n => local_step hB n (hcut hf n) (hG n)
    (fun x hx => ⟨by rw [(hz n x hx).1,zero_smul],fun i => by
      rw [(hz n x hx).1,(hz n x hx).2,zero_smul,zero_apply,zero_smul,add_zero]⟩)
    (h n) (hε n)
  refine ⟨g,fun n => ⟨hg n,hkg n⟩,?_,fun i => ?_⟩
  · have ht : Tendsto (fun n => eLpNorm (fun x => χ n x • f x - f x) 2 volume) atTop (𝓝 0) := by
      refine tail_tendsto (g := fun x => 2 * ‖f x‖) (hf.norm.const_mul 2) fun n x => ⟨?_,?_⟩
      · refine (norm_sub_le _ _).trans ?_
        have hh : ‖χ n x • f x‖ ≤ ‖f x‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hc₁ n x)
        linarith
      · intro hx
        rw [(Heat.Plane.Exhaustion.plateau hx).1,one_smul,sub_self]
    have hs := hε₀.add ht
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) ?_
    intro n
    have heq : g n - f = (g n - fun x => χ n x • f x) + fun x => χ n x • f x - f x := by
      funext x
      simp only [Pi.sub_apply,Pi.add_apply,sub_add_sub_cancel]
    dsimp only
    rw [heq]
    exact (eLpNorm_add_le ((hg n).continuous.aestronglyMeasurable.sub (hcut hf n).1)
      ((hcut hf n).1.sub hf.1) (by norm_num)).trans (add_le_add (he n) le_rfl)
  · let r (n : ℕ) (x : X) := χ n x • w i x - w i x + fderiv ℝ (χ n) x (axis i) • f x
    have ht : Tendsto (fun n => eLpNorm (r n) 2 volume) atTop (𝓝 0) := by
      refine tail_tendsto (g := fun x => 2 * ‖w i x‖ + M * ‖f x‖)
        (((hw i).norm.const_mul 2).add (hf.norm.const_mul M)) fun n x => ⟨?_,?_⟩
      · refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
        · have hh : ‖χ n x • w i x‖ ≤ ‖w i x‖ := by
            rw [norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hc₁ n x)
          linarith
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hd n x i) (norm_nonneg _)
      · intro hx
        obtain ⟨h₁,h₂⟩ := Heat.Plane.Exhaustion.plateau hx
        simp only [r,h₁,h₂,one_smul,sub_self,zero_apply,zero_smul,add_zero]
    have hs := hε₀.add ht
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) ?_
    intro n
    have heq : (fun x => fderiv ℝ (g n) x (axis i) + B i x (g n x) - w i x) =
        (fun x => fderiv ℝ (g n) x (axis i) + B i x (g n x) -
          ((χ n x • (w i x - B i x (f x)) + fderiv ℝ (χ n) x (axis i) • f x) +
            B i x (χ n x • f x))) + r n := by
      funext x
      simp only [r,Pi.add_apply,map_smul,smul_sub]
      abel
    have hmB {u : X → V} (hu : AEStronglyMeasurable u volume) :
        AEStronglyMeasurable (fun x => B i x (u x)) volume :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hB i).aestronglyMeasurable.prodMk hu)
    dsimp only
    rw [heq]
    refine (eLpNorm_add_le ?_ ?_ (by norm_num)).trans (add_le_add (he' n i) le_rfl)
    · exact ((((hg n).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.add
          (hmB (hg n).continuous.aestronglyMeasurable)).sub ((hG n i).1.add (hmB (hcut hf n).1))
    · exact ((hcut (hw i) n).1.sub (hw i).1).add (hcut' hf n i).1

end Curvature.Optical.Planar.LeafSlices
