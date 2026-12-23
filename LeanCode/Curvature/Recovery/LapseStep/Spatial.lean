import Curvature.Recovery.LapseStep.Energy

/-!
# Spatial orders of the lapse gradient

Step 2 of Lemma `st:classical-lapse:recovery-step`. If `Dn` is a path in `H^m`, then so is the
source `V n`: its derivatives are products of a derivative of `V` in `L³` with `1 - n` in `L⁶`, of a
bounded derivative of `V` with a derivative of `Dn` in `L²`, and derivatives of `V` alone. This is
an induction over all potentials at once. Gradient continuity of the energy equation then gives the
order `m + 1`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Curvature.Coulomb Curvature.Coulomb.Window Curvature.Elliptic.WindowEnergy
open scoped Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.LapseStep

open Connection.Buffer (H)
open Coulomb (Mat₃ fluxMap)
open Coulomb.Window (GradientData LebesguePath SobolevPath classical_sobolev gradient_continuity
  path_const path_linear sobolev_of_jets)
open Elliptic.GradientEstimates (equation_congr)
open Elliptic.WindowEnergy (Energy gradientL valueL valueL_apply)
open Mixed (derivs)
open Sobolev (Gradient HasWeakPartial MultiIndex axis classicalGradient)
open Weighted (X degree)

local notation "PathOn" => Connection.Buffer.Path

section Orders

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {a b : ℝ} {k : ℕ∞} {m : ℕ} {f : ℝ → X → V}

/-- The classical derivatives of a path in `H^m` with smooth members are paths in `L²`. -/
theorem derivs_path (h : SobolevPath a b k m f) (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t))
    {α : MultiIndex 3} (hα : degree α ≤ m) : LebesguePath 2 a b k fun t => derivs axis α (f t) := by
  obtain ⟨F, hF, he⟩ := h
  exact ⟨fun t => Sobolev.Multipliers.derivH α (F t), path_linear hF _, fun t ht =>
    classical_sobolev (hf t ht) (he t ht) hα⟩

/-- Smooth functions whose derivatives through order `m` are paths in `L²` form a path in `H^m`. -/
theorem sobolev_of_derivs (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t))
    (h : ∀ α : MultiIndex 3, degree α ≤ m → LebesguePath 2 a b k fun t => derivs axis α (f t)) :
    SobolevPath a b k m f := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨F, hF, he⟩ := h 0 (by simp [degree])
  have hv (t : ℝ) (ht : t ∈ Icc a b) : ⇑(F t) =ᵐ[volume] f t :=
    (he t ht).trans (.of_eq (Mixed.derivs_zero _ _))
  have hw (t : ℝ) (ht : t ∈ Icc a b) {α : MultiIndex 3} (hα : degree α ≤ m) :
      HasWeakPartial ⊤ α (F t) (derivs axis α (f t)) := by
    have hs : ContDiff ℝ m (f t) := (hf t ht).of_le (mod_cast le_top)
    have h₂ := (Sobolev.classical_weak (U := ⊤) hs.contDiffOn α hα).1
    rw [← Mixed.derivs_axis] at h₂
    exact h₂.congr (ae_restrict_of_ae (hv t ht).symm) .rfl
  obtain ⟨G, hG, hg⟩ := sobolev_of_jets (f := F) (n := m) (fun t ht α hα => by
      have hd := Weighted.mem_indices.mp hα
      have hm := (h α hd).memLp ht
      exact ⟨hm.toLp _, (hw t ht hd).congr .rfl (ae_restrict_of_ae hm.coeFn_toLp.symm)⟩)
    fun α hα => (h α hα).congr fun t ht => by
      have h₁ := Weighted.derivative_unique (hw t ht hα)
      rw [Weighted.vol_top] at h₁
      exact h₁.symm
  exact ⟨G, hG, fun t ht => (EventuallyEq.of_eq (by rw [hg t ht])).trans (hv t ht)⟩

/-- One more order follows from the order of the partial derivatives. -/
theorem sobolev_step (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t)) (h₀ : LebesguePath 2 a b k f)
    (h : ∀ i, SobolevPath a b k m fun t x => fderiv ℝ (f t) x (axis i)) :
    SobolevPath a b k (m + 1) f := by
  refine sobolev_of_derivs hf fun α hα => ?_
  induction α using Mixed.index_induction with
  | base => exact h₀.congr fun t _ => .of_eq (Mixed.derivs_zero _ _).symm
  | step α i _ =>
    rw [Weighted.degree_step] at hα
    have hs (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ ∞ fun x => fderiv ℝ (f t) x (axis i) :=
      Elliptic.DifferenceQuotient.coord_smooth (hf t ht) i
    refine (derivs_path (h i) hs (Nat.le_of_succ_le_succ hα)).congr fun t ht => .of_eq ?_
    have h₁ : ContDiff ℝ (m + 1 : ℕ) (f t) := (hf t ht).of_le (mod_cast le_top)
    have h₂ := Connection.Buffer.repeated (β := Mixed.unitIndex i) (α := α) h₁
      (by rw [Weighted.degree_unit]; omega)
    rw [add_comm α, ← h₂]
    refine congrArg (derivs axis α) (funext fun x => ?_)
    have h₃ := Connection.Buffer.step (α := 0) h₁ (by simp [degree]) i x
    rw [zero_add, Mixed.derivs_zero] at h₃
    exact h₃.symm

end Orders

/-- The source `V n` is as regular as the gradient of `n`, for all potentials at once. -/
theorem source_path {a b : ℝ} {k : ℕ∞} {m : ℕ} {n : ℝ → X → ℝ}
    (hn : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (n t)) (hw : LebesguePath 6 a b k fun t x => 1 - n t x)
    (hD : SobolevPath a b k m fun t => classicalGradient (n t)) {V : ℝ → X → ℝ}
    (hV : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (V t)) (hP : ∀ q, SobolevPath a b k q V) :
    SobolevPath a b k m fun t x => V t x * n t x := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hs {V : ℝ → X → ℝ} (hV : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (V t)) (t : ℝ) (ht : t ∈ Icc a b) :
      ContDiff ℝ ∞ fun x => V t x * n t x := (hV t ht).mul (hn t ht)
  have h₀ {V : ℝ → X → ℝ} (hP : ∀ q, SobolevPath a b k q V) :
      LebesguePath 2 a b k fun t x => V t x * n t x := by
    have h₁ : LebesguePath 2 a b k fun t x => V t x * (1 - n t x) :=
      LebesguePath.apply₂ (p := 3) (q := 6) (ContinuousLinearMap.mul ℝ ℝ)
        ((hP 2).power 3 (by norm_num)) hw
    refine ((hP 0).lebesgue.add (h₁.linear (-ContinuousLinearMap.id ℝ ℝ))).congr
      fun t _ => .of_forall fun x => ?_
    change V t x + -(V t x * (1 - n t x)) = _
    ring
  induction m generalizing V with
  | zero =>
    refine sobolev_of_derivs (hs hV) fun α hα => ?_
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hα)]
    exact (h₀ hP).congr fun t _ => .of_eq (Mixed.derivs_zero _ _).symm
  | succ m ih =>
    refine sobolev_step (hs hV) (h₀ hP) fun i => ?_
    have h₁ := ih (hD.mono m.le_succ)
      (fun t ht => Elliptic.DifferenceQuotient.coord_smooth (hV t ht) i)
      fun q => (hP (q + 1)).partial hV i
    have h₂ : SobolevPath a b k m fun t x => V t x * fderiv ℝ (n t) x (axis i) :=
      SobolevPath.apply₂ (ContinuousLinearMap.mul ℝ ℝ)
        ((hP (m + 2)).bounded fun t ht => (hV t ht).continuous)
        ((hD.mono m.le_succ).component i)
    refine (h₂.add h₁).congr fun t ht => funext fun x => ?_
    have hd := ((hV t ht).differentiable (by simp) x).hasFDerivAt.mul
      ((hn t ht).differentiable (by simp) x).hasFDerivAt
    refine (DFunLike.congr_fun hd.fderiv (axis i)).trans ?_
    change V t x * fderiv ℝ (n t) x (axis i) + n t x * fderiv ℝ (V t) x (axis i) = _
    rw [mul_comm (n t x)]
    rfl

namespace LapseField

variable {s₀ s₁ Λ : ℝ} {l : ℕ∞} {G : ℝ → X → Mat₃} {V n : ℝ → X → ℝ} {u : ℝ → Energy}

/-- **Step 2 of** `st:classical-lapse:recovery-step`. The gradient of the lapse is a path in every
`H^m`. -/
theorem gradient_path (h : LapseField s₀ s₁ G V n u) (hs : s₀ < s₁)
    (hG : MetricArray s₀ s₁ Λ l G) (hV : PotentialPath s₀ s₁ l V) (m : ℕ) :
    SobolevPath s₀ s₁ l m fun t => classicalGradient (n t) := by
  have hu := h.energy_path hs hG hV
  have hw : LebesguePath 6 s₀ s₁ l fun t x => 1 - n t x :=
    ⟨fun t => valueL (u t), path_linear hu valueL, fun t ht => by
      have h₁ := h.energy t ht
      rwa [← valueL_apply] at h₁⟩
  have hd (t : ℝ) (ht : t ∈ Icc s₀ s₁) : ContDiff ℝ ∞ (classicalGradient (n t)) :=
    Elliptic.DifferenceQuotient.gradient_smooth (h.smooth t ht)
  let N : Gradient 3 ℝ →L[ℝ] Gradient 3 ℝ := -ContinuousLinearMap.id ℝ _
  have hN {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
      (fun x => N ((u t).gradient x)) =ᵐ[volume] classicalGradient (n t) := by
    filter_upwards [h.gradient_ae ht] with x hx
    change -((u t).gradient x) = _
    rw [hx, neg_neg]
  induction m with
  | zero =>
    refine sobolev_of_derivs hd fun α hα => ?_
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hα)]
    have h₁ : LebesguePath 2 s₀ s₁ l fun t => ⇑(u t).gradient :=
      ⟨fun t => gradientL (u t), path_linear hu gradientL, fun t _ => .of_eq rfl⟩
    exact (h₁.linear N).congr fun t ht => (hN ht).trans (.of_eq (Mixed.derivs_zero _ _).symm)
  | succ m ih =>
    obtain ⟨r, hr, he⟩ := source_path h.smooth hw ih hV.smooth hV.sobolev
    have hg : GradientData s₀ s₁ (MetricArray.lower Λ) (MetricArray.upper Λ) m l
        (fun t x => fluxMap (G t x)) u r fun _ => 0 :=
      { coefficient := (hG.flux_path hs.le (m + 1)).toMultiplier
        smooth := fun t ht => hG.flux_field ht
        symm := fun t ht => hG.flux_symm ht
        lower := MetricArray.lower_pos hG.pos
        order := hG.lower_le
        bounds := fun t ht => hG.flux_form ht
        energy := hu
        scalar := hr
        flux := path_const _ _ _
        equation := fun t ht φ => by
          have h₁ := h.weak hG ht φ
          have h₂ : ⇑(H.value (m + 1) (0 : H (m + 1) (Elliptic.Point))) =ᵐ[volume] 0 := by
            rw [map_zero]
            exact Lp.coeFn_zero _ _ _
          rw [h₁]
          refine congrArg₂ (· - ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
          · filter_upwards [he t ht] with x hx
            rw [hx]
          · filter_upwards [h₂] with x hx
            rw [hx] }
    obtain ⟨F, hF, hf⟩ := gradient_continuity hg
    have h₁ : SobolevPath s₀ s₁ l (m + 1) fun t => ⇑(u t).gradient :=
      ⟨F, hF, fun t ht => .of_eq (by rw [hf t ht])⟩
    obtain ⟨Q, hQ, hq⟩ := h₁.linear N
    exact ⟨Q, hQ, fun t ht => (hq t ht).trans (hN ht)⟩

end LapseField
end Curvature.Recovery.LapseStep
