import Curvature.Exterior.ScaledPhase.Coefficients
import Curvature.Optical.Buffer.GraphChart
import Curvature.Optical.NormalizedPhase.AngleInverse
import Curvature.Optical.TimeLocalInverse

/-!
# Inverse families on a slab and expanding substitutions

For `st:sector:shift`. A smooth family of slice bijections with invertible differentials has an
inverse family which is smooth up to the caps, by the local inverse theorem for the open extensions.
A map of the line, or of the second coordinate of the plane, with derivative at least m multiplies
integrals of nonnegative functions by at most `m⁻¹`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Buffer

section Inverse

variable {I : Set ℝ}

/-- The inverse family of a smooth family of bijections of the slices is smooth up to the caps. -/
theorem slab_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F G : ℝ × E → E} (hF : Slab.Smooth I F) (hl : ∀ t ∈ I, ∀ x, G (t,F (t,x)) = x)
    (hr : ∀ t ∈ I, ∀ y, F (t,G (t,y)) = y)
    (hi : ∀ t ∈ I, ∀ x, (fderiv ℝ (fun x => F (t,x)) x).IsInvertible) : Slab.Smooth I G := by
  rintro ⟨t,y⟩ ⟨ht,-⟩
  obtain ⟨U,g,ho,hu,hg,he⟩ := (hF (t,G (t,y)) ⟨ht,mem_univ _⟩).open_extension
  have h1 : (fderiv ℝ (fun x => g (t,x)) (G (t,y))).IsInvertible := by
    have h2 : (fun x => g (t,x)) =ᶠ[𝓝 (G (t,y))] fun x => F (t,x) := by
      filter_upwards [(Continuous.prodMk_right t).continuousAt.preimage_mem_nhds
        (ho.mem_nhds hu)] with x hx
      exact he ⟨⟨ht,mem_univ _⟩,hx⟩
    rw [h2.fderiv_eq]
    exact hi t ht _
  obtain ⟨e,-,-,-,h2,-,h3,h4,-,-,-,h5⟩ := time_local_inverse (J := I) (p := (t,G (t,y))) (F := F)
    (G := g) ho ⟨hu,ht,mem_univ _⟩ hg (fun z hz => he ⟨hz.2,hz.1⟩) h1
  dsimp only at h2
  rw [hr t ht] at h2
  refine Slab.germ_iff.mpr ⟨e.target,fun z => (e.symm z).2,e.open_target,h2,
    contDiff_snd.comp_contDiffOn h3,?_⟩
  rintro ⟨s,x⟩ ⟨⟨hs,-⟩,hx⟩
  have h6 := h5.2 (show (s,x) ∈ e.target ∩ (I ×ˢ univ) from ⟨hx,hs,mem_univ _⟩)
  have h7 : (e.symm (s,x)).1 = s := h4 _ hx
  have h8 : F (e.symm (s,x)) = x := congrArg Prod.snd h6
  have h9 := hl s hs (e.symm (s,x)).2
  rw [show (s,(e.symm (s,x)).2) = e.symm (s,x) from Prod.ext h7.symm rfl,h8] at h9
  exact h9.symm

/-- A slab family of functions of one variable with derivative bounded below by a positive constant
has a global inverse which is smooth in all variables up to the caps. -/
theorem slab_global_inverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {F : ℝ × (P × ℝ) → ℝ} (hF : Slab.Smooth I F) {c : ℝ} (hc : 0 < c)
    (hd : ∀ t ∈ I, ∀ q, c ≤ fderiv ℝ (fun q => F (t,q)) q (0,1)) :
    ∃ σ : ℝ × (P × ℝ) → ℝ, Slab.Smooth I σ ∧ (∀ t ∈ I, ∀ y s, σ (t,(y,F (t,(y,s)))) = s) ∧
      ∀ t ∈ I, ∀ y v, F (t,(y,σ (t,(y,v)))) = v := by
  classical
  have h1 (t : I) := global_inverse (hF.spatial t.2) hc (hd t t.2)
  choose τ hτ hl hr using h1
  obtain ⟨σ,hσ⟩ : ∃ σ : ℝ × (P × ℝ) → ℝ, ∀ t (ht : t ∈ I) q, σ (t,q) = τ ⟨t,ht⟩ q :=
    ⟨fun z => if h : z.1 ∈ I then τ ⟨z.1,h⟩ z.2 else 0,fun t ht q => dif_pos ht⟩
  have hl' : ∀ t ∈ I, ∀ y s, σ (t,(y,F (t,(y,s)))) = s := fun t ht y s => by
    rw [hσ t ht]
    exact hl ⟨t,ht⟩ y s
  have hr' : ∀ t ∈ I, ∀ y v, F (t,(y,σ (t,(y,v)))) = v := fun t ht y v => by
    rw [hσ t ht]
    exact hr ⟨t,ht⟩ y v
  have h2 : Slab.Smooth I fun z : ℝ × (P × ℝ) => (z.2.1,F z) := fun z hz =>
    Exterior.ScaledPhase.germ_pair ⟨univ,fun z => z.2.1,isOpen_univ,mem_univ _,
      (contDiff_fst.comp contDiff_snd).contDiffOn,.rfl⟩ (hF z hz)
  have h3 := slab_inverse (G := fun z : ℝ × (P × ℝ) => (z.2.1,σ z)) h2
    (fun t ht x => Prod.ext rfl (hl' t ht x.1 x.2)) (fun t ht y => Prod.ext rfl (hr' t ht y.1 y.2))
    fun t ht x => by
      refine NormalizedPhase.fderiv_invertible (f := fun x : P × ℝ => (x.1,F (t,x)))
        (g := fun x : P × ℝ => (x.1,σ (t,x))) ?_ ?_ (fun x => Prod.ext rfl (hl' t ht x.1 x.2))
        (fun y => Prod.ext rfl (hr' t ht y.1 y.2)) x
      · exact (contDiff_fst.prodMk (hF.spatial ht)).differentiable (by simp)
      · have h4 : (fun x : P × ℝ => σ (t,x)) = τ ⟨t,ht⟩ := funext fun x => hσ t ht x
        exact (contDiff_fst.prodMk (h4 ▸ hτ ⟨t,ht⟩)).differentiable (by simp)
  exact ⟨σ,fun z hz => (h3 z hz).postcomp hz isOpen_univ (mem_univ _) contDiff_snd.contDiffOn,
    hl',hr'⟩

end Inverse

section Substitution

/-- Substitution by a map of the line with derivative at least m. -/
theorem lintegral_expand {ζ ζ' : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hd : ∀ z, HasDerivAt ζ (ζ' z) z)
    (hb : ∀ z, m ≤ ζ' z) (g : ℝ → ℝ≥0∞) :
    ∫⁻ z, g (ζ z) ≤ ENNReal.ofReal m⁻¹ * ∫⁻ z, g z := by
  have hi : Function.Injective ζ := (strictMono_of_deriv_pos fun z => by
    rw [(hd z).deriv]
    exact hm.trans_le (hb z)).injective
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun z _ => (hd z).hasDerivWithinAt) hi.injOn g
  have h2 : ENNReal.ofReal m * ∫⁻ z, g (ζ z) ≤ ∫⁻ z, g z := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (h1.symm.le.trans (setLIntegral_le_lintegral _ _))
    rw [setLIntegral_univ]
    exact lintegral_mono fun z =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hb z).trans (le_abs_self _))) _
  calc ∫⁻ z, g (ζ z) = ENNReal.ofReal m⁻¹ * (ENNReal.ofReal m * ∫⁻ z, g (ζ z)) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (inv_pos.mpr hm).le,inv_mul_cancel₀ hm.ne',
          ENNReal.ofReal_one,one_mul]
    _ ≤ _ := mul_le_mul_right h2 _

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

theorem pair_preserving : MeasurePreserving (fun q : ℝ × ℝ => (!₂[q.1,q.2] : R₂))
    ((volume : Measure ℝ).prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

theorem lintegral_pair {g : R₂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g w = ∫⁻ y, ∫⁻ z, g !₂[y,z] := by
  rw [← pair_preserving.lintegral_comp hg]
  exact lintegral_prod _ (hg.comp pair_preserving.measurable).aemeasurable

/-- Substitution in the second coordinate of the plane. -/
theorem lintegral_shear {ζ ζ' : ℝ → ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hζ : Measurable fun q : ℝ × ℝ => ζ q.1 q.2) (hd : ∀ y z, HasDerivAt (ζ y) (ζ' y z) z)
    (hb : ∀ y z, m ≤ ζ' y z) {g : R₂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w : R₂, g !₂[w 0,ζ (w 0) (w 1)] ≤ ENNReal.ofReal m⁻¹ * ∫⁻ w, g w := by
  have h0 : Measurable fun w : R₂ => (w 0,w 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurable
  have h1 : Measurable fun w : R₂ => g !₂[w 0,ζ (w 0) (w 1)] :=
    hg.comp (pair_preserving.measurable.comp
      (h0.fst.prodMk (hζ.comp h0)))
  rw [lintegral_pair h1,lintegral_pair hg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => lintegral_expand hm (hd y) (hb y) fun z => g !₂[y,z]

end Substitution
end Curvature.Optical.Buffer
