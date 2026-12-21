import Curvature.Geometry.Distance
import Curvature.Geometry.AtlasConnection
import Curvature.Calculus.PatchBackground

/-!
# Length before a first exit from a coordinate ball

For `st:global-maximal:placed-patch:exit`, the quadratic bound is
used only on the open ball. The first exit itself is in the chart
by compactness of the inverse image of the closed coordinate ball.
The last piece of a curve is shortened at the chosen prefix time.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsRiemannian
open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {p q : M} {χ : OpenPartialHomeomorph M E}
    {m R : ℝ} (hg : IsRiemannian 𝓘(ℝ,E) g)

local notation "I" => 𝓘(ℝ,E)

private theorem local_displacement (hχ : χ ∈ maximalAtlas I ∞ M) (hm : 0 < m)
    (hc : ∀ y ∈ ball (0:E) R, ∀ v, m^2 * ‖v‖^2 ≤ coefficients χ g y v v)
    {a b : ℝ} {γ : ℝ → M} (hab : a < b) (hs : MapsTo γ (Icc a b) χ.source)
    (hb : MapsTo (χ ∘ γ) (Ioo a b) (ball 0 R))
    (hd : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ENNReal.ofReal (m * ‖χ (γ b) - χ (γ a)‖) ≤ hg.elength γ a b := by
  letI := FiniteDimensional.complete ℝ E
  let t (i : ℕ) := if i = 0 then a else b
  have hw : ContDiffOn ℝ 1 (χ ∘ γ) (Icc a b) :=
    contMDiffOn_iff_contDiffOn.mp (((contMDiffOn_of_mem_maximalAtlas hχ).of_le (by simp)).comp hd hs)
  have hi := hg.integrableOn_speed hab.le hd
  rw [hg.elength_of_integrable hi,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le]
  apply ENNReal.ofReal_le_ofReal
  refine Patch.displacement (w := χ ∘ γ) (t := t) (N := 1) rfl rfl ?_ ?_ hab.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hi) hm.le ?_
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact hab
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact hw
  intro s h
  have hn : s ∉ (Finset.range (1+1)).image t := by
    rintro h'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
    unfold t at h
    by_cases h₀ : i = 0 <;> simp [h₀] at h
  rw [Piecewise.derivative,if_neg hn]
  have hx := hs (Ioo_subset_Icc_self h)
  let v := mfderiv 𝓘(ℝ) I γ s 1
  have he : deriv (χ ∘ γ) s = differential hχ hx v := by
    have H := mfderiv_comp s ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt (by simp))
      ((hd.contMDiffAt (Icc_mem_nhds h.1 h.2)).mdifferentiableAt one_ne_zero)
    rw [mfderiv_eq_fderiv] at H
    exact DFunLike.congr_fun H 1
  have hl := hc (χ (γ s)) (hb h) (differential hχ hx v)
  rw [coefficients_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply,← mul_pow] at hl
  rw [he,hg.speed_eq]
  exact Real.le_sqrt_of_sq_le hl

theorem prefix_length (hχ : χ ∈ maximalAtlas I ∞ M) (hm : 0 < m)
    (hc : ∀ y ∈ ball (0:E) R, ∀ v, m^2 * ‖v‖^2 ≤ coefficients χ g y v v)
    (P : Admissible E p q) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hs : MapsTo P.curve (Icc 0 t) χ.source)
    (hb : MapsTo (χ ∘ P.curve) (Ico 0 t) (ball 0 R)) :
    m * ‖χ (P.curve t) - χ p‖ ≤ hg.length P := by
  have hu (i : ℕ) (hi : i ≤ P.n) : 0 ≤ P.cut i ∧
      ∀ s ∈ Icc 0 (min t (P.cut i)),
        ENNReal.ofReal (m * ‖χ (P.curve s) - χ p‖) ≤ hg.elength P.curve 0 s := by
    induction i with
    | zero =>
      rw [P.first]
      refine ⟨le_rfl,fun s h => ?_⟩
      simp [le_antisymm (h.2.trans (min_le_right _ _)) h.1,P.start]
    | succ i ih =>
      have hcut := P.step i hi
      obtain ⟨h₀,h⟩ := ih (Nat.le_of_succ_le hi)
      refine ⟨h₀.trans hcut.le,fun s hsr => ?_⟩
      obtain ⟨hst,hsi⟩ := le_min_iff.mp hsr.2
      rcases le_or_gt s (P.cut i) with hle|hlt
      · exact h s ⟨hsr.1,le_min hst hle⟩
      have hh := h (P.cut i) ⟨h₀,le_min (hlt.le.trans hst) le_rfl⟩
      have he := hg.local_displacement hχ hm hc hlt
        (hs.mono_left (Icc_subset_Icc h₀ hst))
        (hb.mono_left (fun _ hx => ⟨h₀.trans hx.1.le,hx.2.trans_le hst⟩))
        ((P.smooth i hi).mono (Icc_subset_Icc le_rfl hsi))
      have ht' := norm_sub_le_norm_sub_add_norm_sub (χ (P.curve s)) (χ (P.curve (P.cut i))) (χ p)
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht' hm.le)).trans ?_
      rw [mul_add,ENNReal.ofReal_add (by positivity) (by positivity),add_comm,
        ← hg.elength_add P.curve h₀ hlt.le]
      exact add_le_add hh he
  have he := (hu P.n le_rfl).2 t ⟨ht.1, by rw [P.last]; exact le_min le_rfl ht.2⟩
  have hl : hg.elength P.curve 0 t ≤ ENNReal.ofReal (hg.length P) := by
    rw [← hg.elength_eq_length,← hg.elength_add P.curve ht.1 ht.2]
    exact le_self_add
  exact (ENNReal.ofReal_le_ofReal_iff (hg.length_nonneg P)).mp (he.trans hl)

theorem exit_length [T2Space M] (hχ : χ ∈ maximalAtlas I ∞ M) (hm : 0 < m)
    (ht : closedBall (0:E) R ⊆ χ.target)
    (hc : ∀ y ∈ ball (0:E) R, ∀ v, m^2 * ‖v‖^2 ≤ coefficients χ g y v v)
    (hp : p ∈ χ.source) (hr : ‖χ p‖ < R) (P : Admissible E p q) :
    let D := χ.source ∩ χ ⁻¹' ball 0 R
    (¬MapsTo P.curve (Icc 0 1) D → m * (R - ‖χ p‖) ≤ hg.length P) ∧
    (MapsTo P.curve (Icc 0 1) D → ‖χ q - χ p‖ ≤ m⁻¹ * hg.length P) := by
  intro D
  constructor
  · intro hn
    have ho : IsOpen D := χ.isOpen_inter_preimage Metric.isOpen_ball
    have h₀ : P.curve 0 ∈ D := by rw [P.start]; exact ⟨hp,mem_ball_zero_iff.mpr hr⟩
    obtain ⟨t,hh,hout,hpre,hcl⟩ := Patch.first_exit P.continuous ho h₀
      (by unfold MapsTo at hn; push Not at hn; exact hn)
    have hK := (isCompact_closedBall (0:E) R).image_of_continuousOn (χ.symm.continuousOn.mono ht)
    have hsub : closure D ⊆ χ.symm '' closedBall 0 R :=
      closure_minimal (fun x hx => ⟨χ x,ball_subset_closedBall hx.2,χ.left_inv hx.1⟩) hK.isClosed
    have hx : P.curve t ∈ χ.source := by
      obtain ⟨y,hy,he⟩ := hsub hcl
      rw [← he]
      exact χ.map_target (ht hy)
    have hb : R ≤ ‖χ (P.curve t)‖ := le_of_not_gt fun h => hout ⟨hx,mem_ball_zero_iff.mpr h⟩
    have hs : MapsTo P.curve (Icc 0 t) χ.source := by
      intro s h
      rcases h.2.eq_or_lt with rfl|hs
      · exact hx
      · exact (hpre ⟨h.1,hs⟩).1
    have he := hg.prefix_length hχ hm hc P ⟨hh.1.le,hh.2⟩ hs (fun _ h => (hpre h).2)
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_le_norm_sub_add (χ (P.curve t)) (χ p)] :
      R - ‖χ p‖ ≤ ‖χ (P.curve t) - χ p‖) hm.le).trans he
  · intro h
    have he := hg.prefix_length hχ hm hc P (right_mem_Icc.mpr zero_le_one)
      (fun _ hx => (h hx).1) (fun _ hx => (h (Ico_subset_Icc_self hx)).2)
    rw [P.finish] at he
    exact (le_inv_mul_iff₀ hm).mpr he

end Curvature.IsRiemannian
